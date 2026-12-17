-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_2_qp_optimum_is_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:11:11.139961+00:00
-- url     : https://prove2.me/submissions/68059cbf-7d17-4b18-86d7-feeb43b2cdf8

import Mathlib
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP


namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The active part at load `z`, characterised by the breakpoints around `z`. -/
theorem piece_eq (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k) : N.piece e z = m := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  apply Fin.ext
  simp only [PANetwork.piece]
  have hfil : (Finset.univ.filter fun k : Fin N.K => N.bp e k ≤ z) =
      Finset.univ.filter fun k : Fin N.K => k.val < m.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hlt; push Not at hlt
      have hmK : m.val < N.K := lt_of_le_of_lt hlt k.2
      have := hhi ⟨m.val, hmK⟩ rfl
      have hle : N.bp e ⟨m.val, hmK⟩ ≤ N.bp e k := hmono.monotone (Fin.mk_le_mk.2 hlt |>.trans (le_of_eq rfl))
      linarith
    · intro hk
      have hm1 : m.val - 1 < N.K := by omega
      have := hlo ⟨m.val - 1, hm1⟩ (by simp; omega)
      exact (hmono.monotone (show k ≤ ⟨m.val - 1, hm1⟩ from Fin.mk_le_mk.2 (by omega) |>.trans le_rfl)).trans this
  rw [hfil, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)

/-- `piece e z` satisfies the breakpoint bounds. -/
theorem piece_bounds (hN : N.WellFormed) (e : Fin N.nE) (z : ℝ) :
    (∀ k : Fin N.K, k.val + 1 = (N.piece e z).val → N.bp e k ≤ z) ∧
    (∀ k : Fin N.K, k.val = (N.piece e z).val → z < N.bp e k) := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  constructor
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z) ⊆
        Finset.univ.filter fun k' : Fin N.K => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge; push Not at hge
      have := hmono.monotone (Fin.mk_le_mk.2 hge : k ≤ k'); linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    omega
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => k'.val < k.val + 1) ⊆
        Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hmono.monotone (Fin.mk_le_mk.2 (by omega) : k' ≤ k)).trans hlt
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    have := k.2
    omega

/-- On the closed part `[σ_{e,m}, σ_{e,m+1}]`, the travel time is the affine part `m`
(continuity at the right breakpoint). -/
theorem travelCost_on_part (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hz : 0 ≤ z) (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z ≤ N.bp e k) :
    N.travelCost e z = N.slope e m * z + N.offset e m := by
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  by_cases hlt : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k
  · simp only [PANetwork.travelCost, piece_eq hN e m z hlo hlt]
  push Not at hlt
  obtain ⟨k, hkm, hk⟩ := hlt
  have hzs : z = N.bp e k := le_antisymm (hhi k hkm) hk
  -- a left neighbourhood of `σ = z` on which the active part is `m`
  obtain ⟨a, ha0, haz, hpiece⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < z ∧
      ∀ y ∈ Set.Ico a z, N.piece e y = m := by
    by_cases hm0 : m.val = 0
    · refine ⟨0, le_refl _, hzs ▸ hN.2.2.1 e k, fun y hy => piece_eq hN e m y
        (fun k' hk' => by omega) (fun k' hk' => ?_)⟩
      have : k' = k := Fin.ext (by omega)
      subst this; rw [← hzs]; exact hy.2
    · have hm1 : m.val - 1 < N.K := by omega
      refine ⟨N.bp e ⟨m.val - 1, hm1⟩, (hN.2.2.1 e _).le,
        hzs ▸ hmono (Fin.mk_lt_mk.2 (by omega)), fun y hy => piece_eq hN e m y
        (fun k' hk' => ?_) (fun k' hk' => ?_)⟩
      · have : k' = ⟨m.val - 1, hm1⟩ := Fin.ext (by simp; omega)
        subst this; exact hy.1
      · have : k' = k := Fin.ext (by omega)
        subst this; rw [← hzs]; exact hy.2
  have hcont : ContinuousWithinAt (N.travelCost e) (Set.Ico a z) z :=
    ((hN.2.2.2.2.2.2.1 e) z hz).mono (fun y hy => ha0.trans hy.1)
  have hcl : z ∈ closure (Set.Ico a z) := by rw [closure_Ico haz.ne]; exact ⟨haz.le, le_rfl⟩
  have : (nhdsWithin z (Set.Ico a z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.travelCost e z)) := by
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PANetwork.travelCost, hpiece y hy]
  have h2 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.slope e m * z + N.offset e m)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique h1 h2

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.QP

open PANetwork

variable {N : PANetwork}

theorem sigma_zero (e : Fin N.nE) : N.sigma e 0 = 0 := by simp [PANetwork.sigma]

theorem sigma_succ (e : Fin N.nE) (k : Fin N.K) : N.sigma e k.succ = N.bp e k := by
  simp [PANetwork.sigma]

theorem sigma_nonneg (hN : N.WellFormed) (e : Fin N.nE) (k : Fin (N.K + 1)) :
    0 ≤ N.sigma e k := by
  unfold PANetwork.sigma; split_ifs
  · exact le_refl _
  · exact (hN.2.2.1 e _).le

theorem sigma_strictMono (hN : N.WellFormed) (e : Fin N.nE) : StrictMono (N.sigma e) := by
  intro k l hkl
  have hl : l.val ≠ 0 := by have := Fin.lt_def.1 hkl; omega
  unfold PANetwork.sigma
  rw [dif_neg hl]
  split_ifs with hk
  · exact hN.2.2.1 e _
  · exact hN.2.2.2.1 e (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hkl; omega))

/-- On segment `k`, the marginal segment cost is the edge cost at `σ_{e,k} + y`. -/
theorem seg_marginal (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y : ℝ)
    (hy : 0 ≤ y) (hcap : ∀ j : Fin N.K, j.val = k.val → y ≤ N.segCap e j) :
    N.slope e k * y + N.edgeCost e t (N.sigma e k) = N.edgeCost e t (N.sigma e k + y) := by
  have hlo : ∀ z, N.sigma e k ≤ z → ∀ j : Fin N.K, j.val + 1 = k.val → N.bp e j ≤ z := by
    intro z hz j hj
    have : N.sigma e k = N.bp e j := by
      unfold PANetwork.sigma; rw [dif_neg (by omega)]; congr 1; ext; simp; omega
    linarith
  have hhi : ∀ z, z ≤ N.sigma e k + y → ∀ j : Fin N.K, j.val = k.val → z ≤ N.bp e j := by
    intro z hz j hj
    have h1 := hcap j hj
    have h2 : N.segCap e j = N.bp e j - N.sigma e k := by
      simp only [PANetwork.segCap, sigma_succ]
      congr 2; ext; simp [hj]
    linarith
  have hs0 := sigma_nonneg hN e k
  have e1 := L53.travelCost_on_part hN e k (N.sigma e k) hs0 (hlo _ le_rfl) (hhi _ (by linarith))
  have e2 := L53.travelCost_on_part hN e k (N.sigma e k + y) (by linarith) (hlo _ (by linarith))
    (hhi _ le_rfl)
  simp only [PANetwork.edgeCost, e1, e2]; ring

theorem segCost_diff (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y h : ℝ) :
    N.segCost t e k (y + h) - N.segCost t e k y =
      h * (N.slope e k * y + N.edgeCost e t (N.sigma e k)) + N.slope e k / 2 * h ^ 2 := by
  simp only [PANetwork.segCost]; ring

/-- A short step along a direction of negative slope decreases a quadratic. -/
theorem small_step (D A s : ℝ) (hD : D < 0) (hA : 0 ≤ A) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ s ∧ δ * D + δ ^ 2 * A < 0 := by
  refine ⟨min s (-D / (A + 1)), lt_min hs (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
  set δ := min s (-D / (A + 1))
  have hδ0 : 0 < δ := lt_min hs (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ -D / (A + 1) := min_le_right _ _
  have hδ2 : δ * (A + 1) ≤ -D := by rwa [le_div_iff₀ (by linarith)] at hδ1
  nlinarith

/-- Telescoping: full segments below `k` carry exactly `σ_{e,k}`. -/
theorem sum_caps (e : Fin N.nE) (k : Fin (N.K + 1)) :
    ∑ j : Fin N.K, (if j.val < k.val then N.segCap e j else 0) = N.sigma e k := by
  let σ' : ℕ → ℝ := fun n => if h : n < N.K + 1 then N.sigma e ⟨n, h⟩ else 0
  have hcap : ∀ j : Fin N.K, N.segCap e j = σ' (j.val + 1) - σ' j.val := by
    intro j
    simp only [PANetwork.segCap, σ', dif_pos (show j.val + 1 < N.K + 1 by omega),
      dif_pos (show j.val < N.K + 1 by omega)]
    rfl
  have hsum : ∑ j : Fin N.K, (if j.val < k.val then N.segCap e j else 0) =
      ∑ n ∈ Finset.range k.val, (σ' (n + 1) - σ' n) := by
    rw [Finset.sum_fin_eq_sum_range]
    rw [← Finset.sum_range_add_sum_Ico _ (show k.val ≤ N.K by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico k.val N.K) (fun n hn => by
      rw [Finset.mem_Ico] at hn; simp [show n < N.K by omega, show ¬ n < k.val by omega]), add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp [show n < N.K by omega, hn, hcap]
  rw [hsum, Finset.sum_range_sub]
  simp only [σ', dif_pos k.2, dif_pos (show 0 < N.K + 1 by omega)]
  rw [show (⟨0, _⟩ : Fin (N.K + 1)) = 0 from rfl, sigma_zero, sub_zero]

end CarbonPricingTraffic.QP

namespace CarbonPricingTraffic.QP

open PANetwork

variable {N : PANetwork}

theorem edgeCost_strictMono (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : N.edgeCost e t a < N.edgeCost e t b := by
  simp only [PANetwork.edgeCost]
  have := hN.2.2.2.2.2.2.2.1 e (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab.le)) hab
  linarith

theorem segCap_eq (e : Fin N.nE) (j : Fin N.K) :
    N.segCap e j = N.sigma e j.succ - N.sigma e j.castSucc := rfl

/-- Objective change of a perturbation `y + h`. -/
theorem qpObj_add (t : ℝ) (y h : Fin N.nE → Fin (N.K + 1) → ℝ) :
    N.qpObj t (fun e k => y e k + h e k) - N.qpObj t y =
      ∑ e, ∑ k, (h e k * (N.slope e k * y e k + N.edgeCost e t (N.sigma e k)) +
        N.slope e k / 2 * h e k ^ 2) := by
  simp only [PANetwork.qpObj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  exact segCost_diff t e k (y e k) (h e k)

/-- Step A of Lemma 5.2: in an optimal solution of `(QP_λ)` the segments fill in order. -/
theorem in_order (hN : N.WellFormed) (t : ℝ) {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)}
    (hz : z ∈ N.qpFeasible hN) (hopt : ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2)
    (e : Fin N.nE) (k l : Fin (N.K + 1)) (hkl : k < l) (j : Fin N.K) (hj : j.val = k.val)
    (hk : z.2 e k < N.segCap e j) (hl : 0 < z.2 e l) : False := by
  classical
  obtain ⟨hx, hload, hnn, hcap⟩ := hz
  set y := z.2
  have hjk : j.castSucc = k := Fin.ext hj
  -- marginals
  have hMk : N.slope e k * y e k + N.edgeCost e t (N.sigma e k) =
      N.edgeCost e t (N.sigma e k + y e k) :=
    seg_marginal hN t e k _ (hnn e k) fun j' hj' => by
      have : j' = j := Fin.ext (by omega)
      subst this; rw [← hjk]; exact hcap e j'
  have hMl : N.slope e l * y e l + N.edgeCost e t (N.sigma e l) =
      N.edgeCost e t (N.sigma e l + y e l) :=
    seg_marginal hN t e l _ (hnn e l) fun j' hj' => by
      have : j'.castSucc = l := Fin.ext hj'
      rw [← this]; exact hcap e j'
  have hsucc : N.sigma e j.succ ≤ N.sigma e l :=
    (sigma_strictMono hN e).monotone (Fin.mk_le_mk.2 (by simp; have := Fin.lt_def.1 hkl; omega))
  have hlt : N.edgeCost e t (N.sigma e k + y e k) < N.edgeCost e t (N.sigma e l + y e l) := by
    refine edgeCost_strictMono hN t e (add_nonneg (sigma_nonneg hN e k) (hnn e k)) ?_
    have : N.segCap e j = N.sigma e j.succ - N.sigma e k := by rw [segCap_eq, hjk]
    linarith [hnn e l]
  obtain ⟨δ, hδ0, hδs, hδobj⟩ := small_step
    (N.edgeCost e t (N.sigma e k + y e k) - N.edgeCost e t (N.sigma e l + y e l))
    ((N.slope e k + N.slope e l) / 2) (min (y e l) (N.segCap e j - y e k)) (by linarith)
    (by have := hN.2.2.2.2.1 e k; have := hN.2.2.2.2.1 e l; positivity)
    (lt_min hl (by linarith))
  have hδl : δ ≤ y e l := hδs.trans (min_le_left _ _)
  have hδk : δ ≤ N.segCap e j - y e k := hδs.trans (min_le_right _ _)
  let h : Fin N.nE → Fin (N.K + 1) → ℝ := fun e' k' =>
    if e' = e then (if k' = k then δ else if k' = l then -δ else 0) else 0
  have hne : k ≠ l := hkl.ne
  have hsum : ∀ e', ∑ k', h e' k' = 0 := by
    intro e'
    by_cases he : e' = e
    · rw [Fintype.sum_eq_add (f := fun k' => h e' k') k l hne (fun k' hk' => by
        simp only [h, he, if_true, if_neg hk'.1, if_neg hk'.2])]
      simp only [h, he, if_true, if_neg hne.symm]; ring
    · simp [h, he]
  have hfeas : (z.1, fun e' k' => y e' k' + h e' k') ∈ N.qpFeasible hN := by
    refine ⟨hx, fun e' => ?_, fun e' k' => ?_, fun e' j' => ?_⟩
    · show N.load z.1 e' = ∑ k', (y e' k' + h e' k')
      rw [hload e', Finset.sum_add_distrib, hsum e', add_zero]
    · show 0 ≤ y e' k' + h e' k'
      simp only [h]
      split_ifs with h1 h2 h3
      · linarith [hnn e' k']
      · rw [h1, h3]; linarith
      · linarith [hnn e' k']
      · linarith [hnn e' k']
    · show y e' j'.castSucc + h e' j'.castSucc ≤ N.segCap e' j'
      simp only [h]
      split_ifs with h1 h2 h3
      · rw [show j' = j from Fin.castSucc_injective _ (h2.trans hjk.symm), h1, hjk]
        linarith
      · linarith [hcap e' j']
      · linarith [hcap e' j']
      · linarith [hcap e' j']
  have hdiff := qpObj_add t y h
  rw [Fintype.sum_eq_single e (fun e' he' => by simp [h, he'])] at hdiff
  rw [Fintype.sum_eq_add (f := fun k' => h e k' * (N.slope e k' * y e k' +
      N.edgeCost e t (N.sigma e k')) + N.slope e k' / 2 * h e k' ^ 2) k l hne
      (fun k' hk' => by simp [h, hk'.1, hk'.2])] at hdiff
  simp only [h, if_true, if_neg hne.symm] at hdiff
  rw [hMk, hMl] at hdiff
  have := hopt _ hfeas
  nlinarith

end CarbonPricingTraffic.QP

namespace CarbonPricingTraffic.QP

open PANetwork

variable {N : PANetwork}

/-- Segment profile: if the segments below `k` are full and those above are empty, the total load
is `σ_k + y_k`. -/
theorem sum_profile (e : Fin N.nE) (y : Fin (N.K + 1) → ℝ) (k : Fin (N.K + 1))
    (hlow : ∀ j : Fin N.K, j.castSucc < k → y j.castSucc = N.segCap e j)
    (hhigh : ∀ k', k < k' → y k' = 0) :
    ∑ k', y k' = N.sigma e k + y k := by
  classical
  have hsplit : ∀ k', y k' = (if k' < k then y k' else 0) + (if k' = k then y k' else 0) +
      (if k < k' then y k' else 0) := by
    intro k'
    rcases lt_trichotomy k' k with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  rw [Finset.sum_congr rfl (fun k' _ => hsplit k'), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
  have h3 : ∑ k', (if k < k' then y k' else 0) = 0 :=
    Finset.sum_eq_zero fun k' _ => by
      split_ifs with h
      · exact hhigh k' h
      · rfl
  rw [h3, add_zero, ← sum_caps e k, Fin.sum_univ_castSucc, if_neg (not_lt.2 (Fin.le_last k)),
    add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j.castSucc < k
  · rw [if_pos h, if_pos (show j.val < k.val from h), hlow j h]
  · rw [if_neg h, if_neg (fun h' : j.val < k.val => h h')]

/-- Upward marginal segment of an edge in an optimal solution. -/
theorem up_seg (hN : N.WellFormed) (t : ℝ) {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)}
    (hz : z ∈ N.qpFeasible hN) (hopt : ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2)
    (e : Fin N.nE) :
    ∃ k : Fin (N.K + 1), (∀ j : Fin N.K, j.val = k.val → z.2 e k < N.segCap e j) ∧
      N.slope e k * z.2 e k + N.edgeCost e t (N.sigma e k) = N.edgeCost e t (N.load z.1 e) := by
  classical
  obtain ⟨hx, hload, hnn, hcap⟩ := id hz
  let S := Finset.univ.filter
    (fun k : Fin (N.K + 1) => ∀ j : Fin N.K, j.val = k.val → z.2 e k < N.segCap e j)
  have hlast : Fin.last N.K ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj; exact absurd hj (by simp; omega)
  have hS : S.Nonempty := ⟨_, hlast⟩
  set k := S.min' hS with hkdef
  have hkS : ∀ j : Fin N.K, j.val = k.val → z.2 e k < N.segCap e j :=
    (Finset.mem_filter.1 (S.min'_mem hS)).2
  refine ⟨k, hkS, ?_⟩
  have hsum : N.load z.1 e = N.sigma e k + z.2 e k := by
    rw [hload e]
    apply sum_profile
    · intro j hj
      have hnot : j.castSucc ∉ S := fun hm => absurd (S.min'_le _ hm) (not_le.2 hj)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨j', hj', hge⟩ := hnot
      have : j' = j := Fin.ext (by simpa using hj')
      subst this
      exact le_antisymm (hcap e j') (not_lt.1 hge)
    · intro k' hk'
      refine le_antisymm (not_lt.1 fun hpos => ?_) (hnn e k')
      exact in_order hN t hz hopt e k k' hk' ⟨k.val, by have := Fin.lt_def.1 hk'; omega⟩ rfl
        (hkS _ rfl) hpos
  rw [hsum]
  exact seg_marginal hN t e k _ (hnn e k) fun j hj => (hkS j hj).le

/-- Downward marginal segment of an edge in an optimal solution. -/
theorem down_seg (hN : N.WellFormed) (t : ℝ) {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)}
    (hz : z ∈ N.qpFeasible hN) (hopt : ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2)
    (e : Fin N.nE) :
    ∃ k : Fin (N.K + 1), (0 < N.load z.1 e → 0 < z.2 e k) ∧
      N.slope e k * z.2 e k + N.edgeCost e t (N.sigma e k) = N.edgeCost e t (N.load z.1 e) := by
  classical
  obtain ⟨hx, hload, hnn, hcap⟩ := id hz
  by_cases hpos : 0 < N.load z.1 e
  · let S := Finset.univ.filter (fun k : Fin (N.K + 1) => 0 < z.2 e k)
    have hS : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have : ∑ k, z.2 e k ≤ 0 :=
        Finset.sum_nonpos fun k _ => not_lt.1 (hne (Finset.mem_univ k))
      rw [hload e] at hpos; linarith
    set k := S.max' hS with hkdef
    have hkS : 0 < z.2 e k := (Finset.mem_filter.1 (S.max'_mem hS)).2
    refine ⟨k, fun _ => hkS, ?_⟩
    have hsum : N.load z.1 e = N.sigma e k + z.2 e k := by
      rw [hload e]
      apply sum_profile
      · intro j hj
        refine le_antisymm (hcap e j) (not_lt.1 fun hlt => ?_)
        exact in_order hN t hz hopt e j.castSucc k hj j rfl hlt hkS
      · intro k' hk'
        refine le_antisymm (not_lt.1 fun hp => ?_) (hnn e k')
        exact absurd (S.le_max' k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)) (not_le.2 hk')
    rw [hsum]
    exact seg_marginal hN t e k _ (hnn e k) fun j hj => by
      have : j.castSucc = k := Fin.ext hj
      rw [← this]; exact hcap e j
  · have h0 : N.load z.1 e = 0 :=
      le_antisymm (not_lt.1 hpos) (by rw [hload e]; exact Finset.sum_nonneg fun k _ => hnn e k)
    have hy0 : z.2 e 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn e k)).1 (by rw [← hload e, h0]) 0
        (Finset.mem_univ _)
    refine ⟨0, fun h => absurd h hpos, ?_⟩
    rw [hy0, h0, sigma_zero]; ring

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem pricedCost_eq' (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

theorem load_ge (x : N.PFlow) (hx : ∀ ip, 0 ≤ x ip) (ip : Σ i : Fin N.nI, N.SPath i)
    (e : Fin N.nE) (he : e ∈ ip.2.1) : x ip ≤ N.load x e := by
  classical
  unfold PANetwork.load
  calc x ip = (if e ∈ ip.2.1 then x ip else 0) := by rw [if_pos he]
    _ ≤ ∑ ip', (if e ∈ ip'.2.1 then x ip' else 0) :=
      Finset.single_le_sum (f := fun ip' : (Σ i : Fin N.nI, N.SPath i) =>
        if e ∈ ip'.2.1 then x ip' else 0)
        (fun ip' _ => by by_cases h : e ∈ ip'.2.1 <;> simp [h, hx ip']) (Finset.mem_univ ip)

theorem sum_sigma_ite (i' i : Fin N.nI) (q : N.SPath i) (ε : ℝ)
    (dec : ∀ a b : (Σ i, N.SPath i), Decidable (a = b)) :
    ∑ p' : N.SPath i', @ite _ ((⟨i', p'⟩ : Σ i, N.SPath i) = ⟨i, q⟩) (dec _ _) ε 0 =
      if i' = i then ε else 0 := by
  by_cases hi : i' = i
  · subst hi
    rw [if_pos rfl, Finset.sum_eq_single q]
    · exact if_pos rfl
    · intro b _ hb
      exact if_neg fun h => hb (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · intro h; exact absurd (Finset.mem_univ q) h
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun p' _ => if_neg fun h => hi (Sigma.mk.inj_iff.1 h).1

/-- Lemma 5.2 (structure): the path flow of an optimal solution of `(QP_λ)` is a Wardrop
equilibrium for `c^λ`. -/
theorem opt_mem_WEq (hN : N.WellFormed) (t : ℝ) {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)}
    (hz : z ∈ N.qpFeasible hN) (hopt : ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2) :
    z.1 ∈ N.WEq hN t := by
  classical
  obtain ⟨hx, hload, hnn, hcap⟩ := id hz
  obtain ⟨hx0, hxd⟩ : (∀ ip, 0 ≤ z.1 ip) ∧ ∀ i', ∑ p' : N.SPath i', z.1 ⟨i', p'⟩ = N.dem i' :=
    id hx
  choose sU hsU hmU using up_seg hN t hz hopt
  choose sD hsD hmD using down_seg hN t hz hopt
  set x := z.1 with hxdef
  set y := z.2 with hydef
  set c : Fin N.nE → ℝ := fun e => N.edgeCost e t (N.load x e) with hcdef
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop]
  refine ⟨hx, fun i p q hp => ?_⟩
  rw [pricedCost_eq', pricedCost_eq']
  change (p.1.map c).sum ≤ (q.1.map c).sum
  by_contra hlt
  push Not at hlt
  have hpq : p ≠ q := by rintro rfl; exact lt_irrefl _ hlt
  -- room
  have hroom : ∀ e, ∃ u : ℝ, 0 < u ∧ (∀ j : Fin N.K, j.castSucc = sU e → u ≤ N.segCap e j - y e j.castSucc) ∧
      (0 < N.load x e → u ≤ y e (sD e)) := by
    intro e
    have hv : ∃ v : ℝ, 0 < v ∧ (0 < N.load x e → v ≤ y e (sD e)) := by
      by_cases hl : 0 < N.load x e
      · exact ⟨y e (sD e), hsD e hl, fun _ => le_rfl⟩
      · exact ⟨1, one_pos, fun h => absurd h hl⟩
    obtain ⟨v, hv0, hv⟩ := hv
    by_cases hK : (sU e).val < N.K
    · set j0 : Fin N.K := ⟨(sU e).val, hK⟩
      have hj0 : y e (sU e) < N.segCap e j0 := hsU e j0 rfl
      refine ⟨min v (N.segCap e j0 - y e (sU e)), lt_min hv0 (by linarith), fun j hj => ?_,
        fun h => (min_le_left _ _).trans (hv h)⟩
      have : j = j0 := Fin.ext (by rw [show j0.val = (sU e).val from rfl, ← hj]; rfl)
      subst this; rw [hj]; exact min_le_right _ _
    · refine ⟨v, hv0, fun j hj => absurd (hj ▸ j.isLt : (sU e).val < N.K) hK, hv⟩
  choose u hu0 huU huD using hroom
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ x ⟨i, p⟩ ∧ ∀ e, ρ ≤ u e := by
    rcases isEmpty_or_nonempty (Fin N.nE) with hE | hE
    · exact ⟨x ⟨i, p⟩, hp, le_rfl, fun e => (IsEmpty.false e).elim⟩
    · obtain ⟨e0, -, he0⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
      exact ⟨min (x ⟨i, p⟩) (u e0), lt_min hp (hu0 e0), min_le_left _ _,
        fun e => (min_le_right _ _).trans (he0 e (Finset.mem_univ e))⟩
  obtain ⟨ρ, hρ0, hρp, hρu⟩ := hρ
  let a : Fin N.nE → ℝ := fun e =>
    if e ∈ q.1 ∧ e ∉ p.1 then N.slope e (sU e) / 2 else
      if e ∈ p.1 ∧ e ∉ q.1 then N.slope e (sD e) / 2 else 0
  have ha : ∀ e, 0 ≤ a e := fun e => by
    simp only [a]
    have := hN.2.2.2.2.1 e (sU e); have := hN.2.2.2.2.1 e (sD e)
    split_ifs <;> positivity
  obtain ⟨ε, hε0, hερ, hεobj⟩ :=
    small_step ((q.1.map c).sum - (p.1.map c).sum) (∑ e, a e) ρ (by linarith)
      (Finset.sum_nonneg fun e _ => ha e) hρ0
  let d : Fin N.nE → ℝ := fun e => (if e ∈ q.1 then 1 else 0) - (if e ∈ p.1 then 1 else 0)
  let h : Fin N.nE → Fin (N.K + 1) → ℝ := fun e k =>
    if e ∈ q.1 ∧ e ∉ p.1 then (if k = sU e then ε else 0) else
      if e ∈ p.1 ∧ e ∉ q.1 then (if k = sD e then -ε else 0) else 0
  let x' : N.PFlow := fun ip =>
    x ip + (if ip = ⟨i, q⟩ then ε else 0) - (if ip = ⟨i, p⟩ then ε else 0)
  have hsumh : ∀ e, ∑ k, h e k = ε * d e := by
    intro e
    by_cases hq : e ∈ q.1 <;> by_cases hpp : e ∈ p.1 <;> simp [h, d, hq, hpp]
  have hload' : ∀ e, N.load x' e = N.load x e + ε * d e := by
    intro e
    have hsplit : N.load x' e = N.load x e +
        (∑ ip : (Σ i : Fin N.nI, N.SPath i), if ip = ⟨i, q⟩ then (if e ∈ ip.2.1 then ε else 0) else 0) -
        (∑ ip : (Σ i : Fin N.nI, N.SPath i), if ip = ⟨i, p⟩ then (if e ∈ ip.2.1 then ε else 0) else 0) := by
      simp only [PANetwork.load, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ip _ => ?_
      simp only [x']
      by_cases h1 : ip = ⟨i, q⟩ <;> by_cases h2 : ip = ⟨i, p⟩ <;> by_cases h3 : e ∈ ip.2.1 <;>
        simp [h1, h2, h3]
    rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, d]
    by_cases hq : e ∈ q.1 <;> by_cases hpp : e ∈ p.1 <;> simp [hq, hpp] <;> ring
  have hfeas : (x', fun e k => y e k + h e k) ∈ N.qpFeasible hN := by
    refine ⟨?_, fun e => ?_, fun e k => ?_, fun e j => ?_⟩
    · show (∀ ip, 0 ≤ x' ip) ∧ ∀ i', ∑ p' : N.SPath i', x' ⟨i', p'⟩ = N.dem i'
      refine ⟨fun ip => ?_, fun i' => ?_⟩
      · simp only [x']
        by_cases h2 : ip = ⟨i, p⟩
        · have h1 : ip ≠ ⟨i, q⟩ := by
            rw [h2]; intro h'; exact hpq (eq_of_heq (Sigma.mk.inj_iff.1 h').2)
          rw [if_neg h1, if_pos h2, h2]; linarith
        · rw [if_neg h2]; have := hx0 ip; split_ifs <;> linarith
      · show ∑ p' : N.SPath i', (x ⟨i', p'⟩ + (if (⟨i', p'⟩ : Σ i, N.SPath i) = ⟨i, q⟩ then ε else 0) -
          (if (⟨i', p'⟩ : Σ i, N.SPath i) = ⟨i, p⟩ then ε else 0)) = N.dem i'
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hxd i', sum_sigma_ite i' i q ε,
          sum_sigma_ite i' i p ε]
        ring
    · show N.load x' e = ∑ k, (y e k + h e k)
      rw [hload', Finset.sum_add_distrib, hsumh, ← hload e]
    · show 0 ≤ y e k + h e k
      have := hnn e k
      simp only [h]
      split_ifs with h1 h2 h3 h4
      · linarith
      · linarith
      · rw [h4]
        have hl : 0 < N.load x e := lt_of_lt_of_le hp (load_ge x hx0 ⟨i, p⟩ e h3.1)
        linarith [huD e hl, hρu e]
      · linarith
      · linarith
    · show y e j.castSucc + h e j.castSucc ≤ N.segCap e j
      have := hcap e j
      simp only [h]
      split_ifs with h1 h2 h3 h4
      · linarith [huU e j h2, hρu e]
      · linarith
      · linarith
      · linarith
      · linarith
  have hdiff := qpObj_add t y h
  have hedge : ∀ e, ∑ k, (h e k * (N.slope e k * y e k + N.edgeCost e t (N.sigma e k)) +
      N.slope e k / 2 * h e k ^ 2) = ε * (d e * c e) + ε ^ 2 * a e := by
    intro e
    by_cases hq : e ∈ q.1 <;> by_cases hpp : e ∈ p.1
    · simp [h, d, a, hq, hpp]
    · rw [Fintype.sum_eq_single (sU e) (fun k hk => by simp [h, hq, hpp, hk])]
      simp only [h, d, a, hq, hpp, if_true, not_false_eq_true, and_self]
      rw [hmU e]; simp; ring
    · rw [Fintype.sum_eq_single (sD e) (fun k hk => by simp [h, hq, hpp, hk])]
      simp only [h, d, a, hq, hpp, if_true, if_false, not_false_eq_true, and_self, and_true,
        and_false, false_and]
      rw [hmD e]; simp; ring
    · simp [h, d, a, hq, hpp]
  rw [Finset.sum_congr rfl fun e _ => hedge e, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hdiff
  have hdc : ∑ e, d e * c e = (q.1.map c).sum - (p.1.map c).sum := by
    rw [list_sum_eq_ite _ q.2.1, list_sum_eq_ite _ p.2.1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [d]; split_ifs <;> ring
  rw [hdc] at hdiff
  have := hopt _ hfeas
  simp only at this
  linarith

end CarbonPricingTraffic.QP

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (t : ℝ)
    (ht : 0 ≤ t) (z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)) (hz : z ∈ N.qpFeasible hN)
    (hopt : ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2) :
    z.1 ∈ N.WEq hN t :=
  QP.opt_mem_WEq hN t hz hopt
