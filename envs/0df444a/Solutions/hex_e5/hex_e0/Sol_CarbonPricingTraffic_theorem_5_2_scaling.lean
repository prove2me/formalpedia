-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:06:02.819675+00:00
-- url     : https://prove2.me/submissions/ddb93e2f-56bf-45f4-aae1-847503d1b82b

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic.S52

open PANetwork

/-- `N` with modified numerical data (same graph and commodities). -/
abbrev mod (N : PANetwork) (dem' : Fin N.nI → ℝ) (bp' : Fin N.nE → Fin N.K → ℝ)
    (slope' offset' : Fin N.nE → Fin (N.K + 1) → ℝ) (ext' : Fin N.nE → ℝ) : PANetwork :=
  { N with dem := dem', bp := bp', slope := slope', offset := offset', ext := ext' }

theorem pricedCost_eq' {N : PANetwork} (hN : N.WellFormed) (t : ℝ) (x : N.PFlow)
    (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

section
variable (N : PANetwork) (dem' : Fin N.nI → ℝ) (bp' : Fin N.nE → Fin N.K → ℝ)
    (slope' offset' : Fin N.nE → Fin (N.K + 1) → ℝ) (ext' : Fin N.nE → ℝ)

local notation "N'" => mod N dem' bp' slope' offset' ext'

theorem isWalk_iff : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV),
    (N').IsWalk v l w ↔ N.IsWalk v l w := by
  intro l
  induction l with
  | nil => intro v w; simp only [PANetwork.IsWalk]
  | cons e l ih => intro v w; simp only [PANetwork.IsWalk]; exact and_congr Iff.rfl (ih _ _)

theorem walkNodes_eq : ∀ (l : List (Fin N.nE)) (v : Fin N.nV),
    (N').walkNodes v l = N.walkNodes v l := by
  intro l
  induction l with
  | nil => intro v; rfl
  | cons e l ih => intro v; simp only [PANetwork.walkNodes]; rw [ih]

/-- Simple paths of the modified network are those of `N`. -/
def spE (v w : Fin N.nV) : (N').SPathBetween v w ≃ N.SPathBetween v w where
  toFun p := ⟨p.1, p.2.1, (isWalk_iff N dem' bp' slope' offset' ext' _ _ _).1 p.2.2.1,
    by rw [← walkNodes_eq N dem' bp' slope' offset' ext']; exact p.2.2.2⟩
  invFun p := ⟨p.1, p.2.1, (isWalk_iff N dem' bp' slope' offset' ext' _ _ _).2 p.2.2.1,
    by rw [walkNodes_eq N dem' bp' slope' offset' ext']; exact p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport of path flows. -/
def tr (x : N.PFlow) : (N').PFlow := fun ip => x ⟨ip.1, spE N dem' bp' slope' offset' ext' _ _ ip.2⟩

theorem load_tr (y : N.PFlow) (e : Fin N.nE) :
    (N').load (tr N dem' bp' slope' offset' ext' y) e = N.load y e := by
  classical
  simp only [PANetwork.load]
  exact Fintype.sum_equiv (Equiv.sigmaCongrRight fun i => spE N dem' bp' slope' offset' ext' _ _)
    _ _ (fun _ => rfl)

theorem core (hN : N.WellFormed) (hN' : (N').WellFormed) (M L : ℝ) (hM : 0 < M) (hL : 0 < L)
    (hdem : ∀ i, dem' i = M * N.dem i) (hext : ∀ e, ext' e = L * N.ext e)
    (htc : ∀ e z, (N').travelCost e (M * z) = L * N.travelCost e z) (x : N.PFlow) (s : ℝ) :
    (tr N dem' bp' slope' offset' ext' (M • x) ∈ (N').WEq hN' s ↔ x ∈ N.WEq hN s) ∧
      (N').Gx (tr N dem' bp' slope' offset' ext' (M • x)) = M * L * N.Gx x := by
  classical
  set E := spE N dem' bp' slope' offset' ext' with hE
  have hl : ∀ e, (N').load (tr N dem' bp' slope' offset' ext' (M • x)) e = M * N.load x e := by
    intro e
    rw [load_tr]
    simp only [PANetwork.load, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hc : ∀ e : Fin N.nE,
      (N').edgeCost e s ((N').load (tr N dem' bp' slope' offset' ext' (M • x)) e) =
        L * N.edgeCost e s (N.load x e) := by
    intro e
    simp only [PANetwork.edgeCost]
    rw [hl, htc]
    show L * N.travelCost e (N.load x e) + ext' e * s = _
    rw [hext]; ring
  have hpc : ∀ l : List (Fin N.nE),
      (l.map fun e => (N').edgeCost e s ((N').load (tr N dem' bp' slope' offset' ext' (M • x)) e)).sum =
        L * (l.map fun e => N.edgeCost e s (N.load x e)).sum := by
    intro l
    rw [← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun e _ => hc e)
  refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, ?_⟩
  · obtain ⟨⟨h0, hd⟩, hw⟩ := hx
    refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
    · have := h0 ⟨ip.1, (E _ _).symm ip.2⟩
      change 0 ≤ M * x ⟨ip.1, E _ _ ((E _ _).symm ip.2)⟩ at this
      erw [Equiv.apply_symm_apply] at this
      exact (mul_nonneg_iff_of_pos_left hM).1 this
    · have := hd i
      change ∑ p : (N').SPath i, M * x ⟨i, E _ _ p⟩ = dem' i at this
      rw [Fintype.sum_equiv (E _ _) _ (fun p => M * x ⟨i, p⟩) (fun _ => rfl), ← Finset.mul_sum] at this
      have h2 : dem' i = M * N.dem i := hdem i
      exact mul_left_cancel₀ hM.ne' (this.trans h2)
    · have h1 := hw i ((E _ _).symm p) ((E _ _).symm q) (by
        change 0 < M * x ⟨i, E _ _ ((E _ _).symm p)⟩
        erw [Equiv.apply_symm_apply]; positivity)
      rw [pricedCost_eq', pricedCost_eq'] at h1 ⊢
      change (List.map _ p.1).sum ≤ (List.map _ q.1).sum at h1
      rw [hpc, hpc] at h1
      exact le_of_mul_le_mul_left h1 hL
  · obtain ⟨⟨h0, hd⟩, hw⟩ := hx
    refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
    · change 0 ≤ M * x _; exact mul_nonneg hM.le (h0 _)
    · change ∑ p : (N').SPath i, M * x ⟨i, E _ _ p⟩ = dem' i
      rw [Fintype.sum_equiv (E _ _) _ (fun p => M * x ⟨i, p⟩) (fun _ => rfl), ← Finset.mul_sum]
      have h2 : dem' i = M * N.dem i := hdem i
      rw [h2]
      exact congrArg _ (hd i)
    · have hp' : 0 < x ⟨i, E _ _ p⟩ := by
        change 0 < M * x _ at hp; exact pos_of_mul_pos_right hp hM.le
      have h1 := hw i (E _ _ p) (E _ _ q) hp'
      rw [pricedCost_eq', pricedCost_eq'] at h1 ⊢
      change (List.map _ p.1).sum ≤ (List.map _ q.1).sum
      rw [hpc, hpc]
      exact mul_le_mul_of_nonneg_left h1 hL.le
  · simp only [PANetwork.Gx]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.sigmaCongrRight fun i => E _ _) _ _ (fun ip => ?_)
    change (ip.2.1.map ext').sum * (M * x _) = _
    rw [List.map_congr_left (fun e _ => hext e), List.sum_map_mul_left]
    change _ = M * L * ((ip.2.1.map N.ext).sum * x _)
    ring_nf
    rfl

theorem set_eq (hN : N.WellFormed) (hN' : (N').WellFormed) (M L : ℝ) (hM : 0 < M) (hL : 0 < L)
    (hdem : ∀ i, dem' i = M * N.dem i) (hext : ∀ e, ext' e = L * N.ext e)
    (htc : ∀ e z, (N').travelCost e (M * z) = L * N.travelCost e z) (B : ℝ) :
    {s : ℝ | 0 ≤ s ∧ ∃ x ∈ (N').WEq hN' s, (N').Gx x ≤ M * L * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} := by
  classical
  set E := spE N dem' bp' slope' offset' ext' with hE
  ext s
  constructor
  · rintro ⟨hs, x', hx', hG⟩
    let x : N.PFlow := fun ip => M⁻¹ * x' ⟨ip.1, (E _ _).symm ip.2⟩
    have hx : tr N dem' bp' slope' offset' ext' (M • x) = x' := by
      funext ip
      change M * (M⁻¹ * x' ⟨ip.1, (E _ _).symm (E _ _ ip.2)⟩) = x' ip
      rw [Equiv.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    obtain ⟨c1, c2⟩ := core N dem' bp' slope' offset' ext' hN hN' M L hM hL hdem hext htc x s
    rw [hx] at c1 c2
    refine ⟨hs, x, c1.1 hx', ?_⟩
    rw [c2] at hG
    exact le_of_mul_le_mul_left hG (mul_pos hM hL)
  · rintro ⟨hs, x, hx, hG⟩
    obtain ⟨c1, c2⟩ := core N dem' bp' slope' offset' ext' hN hN' M L hM hL hdem hext htc x s
    refine ⟨hs, _, c1.2 hx, ?_⟩
    rw [c2]
    exact mul_le_mul_of_nonneg_left hG (mul_pos hM hL).le

end

end CarbonPricingTraffic.S52

namespace CarbonPricingTraffic.S52

open PANetwork

section
variable (N : PANetwork) (M : ℝ)

local notation "NA" => mod N (fun i => M * N.dem i) (fun e k => M * N.bp e k)
  (fun e k => N.slope e k / M) N.offset N.ext
local notation "NB" => mod N N.dem N.bp (fun e k => M * N.slope e k)
  (fun e k => M * N.offset e k) (fun e => M * N.ext e)

theorem piece_A (hM : 0 < M) (e : Fin N.nE) (z : ℝ) : (NA).piece e z = N.piece e (z / M) := by
  apply Fin.ext
  simp only [PANetwork.piece]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  show M * N.bp e k ≤ z ↔ N.bp e k ≤ z / M
  rw [le_div_iff₀ hM, mul_comm]

theorem tc_A (hM : 0 < M) (e : Fin N.nE) (z : ℝ) :
    (NA).travelCost e z = N.travelCost e (z / M) := by
  simp only [PANetwork.travelCost]
  rw [piece_A N M hM]
  show N.slope e _ / M * z + N.offset e _ = _
  ring

theorem tc_B (e : Fin N.nE) (z : ℝ) : (NB).travelCost e z = M * N.travelCost e z := by
  simp only [PANetwork.travelCost]
  show M * N.slope e (N.piece e z) * z + M * N.offset e (N.piece e z) = _
  ring

theorem wf_A (hN : N.WellFormed) (hM : 0 < M) : (NA).WellFormed := by
  obtain ⟨hd, hp, hb, hmono, hs, he, hc, hsm, hnn⟩ := hN
  refine ⟨fun i => mul_pos hM (hd i), fun i => ⟨(spE N (fun i => M * N.dem i) (fun e k => M * N.bp e k) (fun e k => N.slope e k / M) N.offset N.ext _ _).symm (Classical.choice (hp i))⟩,
    fun e k => mul_pos hM (hb e k), fun e => (hmono e).const_mul hM,
    fun e k => div_pos (hs e k) hM, he, fun e => ?_, fun e => ?_, fun e z hz => ?_⟩
  · have : (NA).travelCost e = fun z => N.travelCost e (z / M) := funext (tc_A N M hM e)
    rw [this]
    exact (hc e).comp (continuousOn_id.div_const M) (fun z hz => div_nonneg hz hM.le)
  · intro a ha b hb hab
    rw [tc_A N M hM, tc_A N M hM]
    exact hsm e (div_nonneg ha hM.le) (div_nonneg hb hM.le) (div_lt_div_of_pos_right hab hM)
  · rw [tc_A N M hM]; exact hnn e _ (div_nonneg hz hM.le)

theorem wf_B (hN : N.WellFormed) (hM : 0 < M) : (NB).WellFormed := by
  obtain ⟨hd, hp, hb, hmono, hs, he, hc, hsm, hnn⟩ := hN
  refine ⟨hd, fun i => ⟨(spE N N.dem N.bp (fun e k => M * N.slope e k) (fun e k => M * N.offset e k) (fun e => M * N.ext e) _ _).symm (Classical.choice (hp i))⟩,
    hb, hmono, fun e k => mul_pos hM (hs e k), fun e => mul_nonneg hM.le (he e), fun e => ?_,
    fun e => ?_, fun e z hz => ?_⟩
  · have : (NB).travelCost e = fun z => M * N.travelCost e z := funext (tc_B N M e)
    rw [this]
    exact continuousOn_const.mul (hc e)
  · intro a ha b hb hab
    rw [tc_B N M, tc_B N M]
    exact mul_lt_mul_of_pos_left (hsm e ha hb hab) hM
  · rw [tc_B N M]; exact mul_nonneg hM.le (hnn e z hz)

end

theorem main (N : PANetwork) (hN : N.WellFormed) (M : ℝ) (hM : 0 < M) (B : ℝ) :
    (∃ hN' : ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).WellFormed,
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).WEq hN' s,
        ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).Gx x ≤ M * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}) ∧
    (∃ hN' : ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).WellFormed,
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).WEq hN' s,
        ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).Gx x ≤ M * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}) := by
  refine ⟨⟨wf_A N M hN hM, ?_⟩, ⟨wf_B N M hN hM, ?_⟩⟩
  · have h := set_eq N (fun i => M * N.dem i) (fun e k => M * N.bp e k)
      (fun e k => N.slope e k / M) N.offset N.ext hN (wf_A N M hN hM) M 1 hM one_pos
      (fun i => rfl) (fun e => (one_mul _).symm)
      (fun e z => by rw [tc_A N M hM, mul_div_cancel_left₀ _ hM.ne', one_mul]) B
    rw [mul_one] at h
    exact h
  · have h := set_eq N N.dem N.bp (fun e k => M * N.slope e k) (fun e k => M * N.offset e k)
      (fun e => M * N.ext e) hN (wf_B N M hN hM) 1 M one_pos hM
      (fun i => (one_mul _).symm) (fun e => rfl)
      (fun e z => by rw [tc_B N M, one_mul]) B
    rw [one_mul] at h
    exact h

end CarbonPricingTraffic.S52

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (M : ℝ) (hM : 0 < M) (B : ℝ) :
    (∃ hN' : ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).WellFormed,
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).WEq hN' s,
        ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).Gx x ≤ M * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}) ∧
    (∃ hN' : ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).WellFormed,
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).WEq hN' s,
        ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).Gx x ≤ M * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}) :=
  CarbonPricingTraffic.S52.main N hN M hM B
