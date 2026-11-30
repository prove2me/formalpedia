-- Prove2me | solution 1 for SwitchingRegret.Dyadic.cont_invariants
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:36.946285+00:00
-- url     : https://prove2.me/submissions/a22b9ab7-22db-4b9c-ad50-3bb69f83cc23

import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
import Theorems.hex_2f.hex_11.Thm_SwitchingRegret_Dyadic_dyadic_counts

open MeasureTheory

namespace SwitchingRegret.Dyadic.Inv
open SwitchingRegret.Dyadic

theorem stateAfter_succ {K T : ℕ} [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T)
    (restart : Bool) (tau j n : ℕ) :
    stateAfter ell seeds restart tau j (n + 1) =
      if n + 1 < tau then stateAfter ell seeds restart tau j n else
        update restart (n + 1)
          (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch))
          (ell (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch)).arm) := rfl

theorem cont_eq {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) :
    cont ell j tau xi t = choose (stateAfter ell (fun _ => xi) false tau j (t - 1)) t xi := rfl

theorem expUpdate_pos {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) (r : ℝ)
    (hx : ∀ i, 0 < x i) (i : ι) : 0 < expUpdate x y r i := by
  unfold expUpdate
  apply div_pos (mul_pos (hx i) (Real.exp_pos _))
  exact Finset.sum_pos (fun k _ => mul_pos (hx k) (Real.exp_pos _)) Finset.univ_nonempty

theorem expUpdate_sum {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) (r : ℝ)
    (hx : ∀ i, 0 < x i) : ∑ i, expUpdate x y r i = 1 := by
  unfold expUpdate
  rw [← Finset.sum_div]
  apply div_self
  exact (Finset.sum_pos (fun k _ => mul_pos (hx k) (Real.exp_pos _)) Finset.univ_nonempty).ne'

theorem first_le_last {T : ℕ} (J : Dyad T) : first J ≤ last J := by
  unfold first last
  have := Nat.one_le_two_pow (n := J.2.val)
  nlinarith

def StInv {K T : ℕ} (tau j n : ℕ) (xi : EpochSeed T) (s : State K T) : Prop :=
  s.epoch = j ∧ simplex s.q ∧ (∀ i, 1 / ((K : ℝ) * T) ≤ s.q i) ∧
  (∀ J, J ∈ s.active ↔ (J ∈ future T tau ∧ first J ≤ n ∧ n < last J)) ∧
  (∀ J ∈ s.active, s.rates J = intervalRate K T j xi J) ∧
  (∀ J i, 0 < s.x J i) ∧ (∀ J, mass (s.x J) < 1)

theorem alpha_card_le {K T : ℕ} (hK : 2 ≤ K) (hT : K < T) (A : Finset (Dyad T)) (t : ℕ)
    (hA : ∀ J ∈ A, J ∈ dyadics T ∧ t ∈ rounds J) : alpha T * (A.card : ℝ) ≤ 1 / 2 := by
  obtain ⟨hlog, h8, -, h9, h5, -⟩ := constants_facts hK hT
  have hT1 : 1 ≤ T := by omega
  obtain ⟨-, -, -, hcnt, -⟩ := dyadic_counts T hT1
  have hsub : A ⊆ (dyadics T).filter fun J => t ∈ rounds J := by
    intro J hJ; rw [Finset.mem_filter]; exact hA J hJ
  have hc : (A.card : ℝ) ≤ (Nat.log 2 T : ℝ) + 1 := by
    have := (Finset.card_le_card hsub).trans (hcnt t)
    exact_mod_cast this
  have hL : (9 : ℝ) ≤ L T := by exact_mod_cast h9
  have hc2 : (A.card : ℝ) ≤ (5 / 16) * L T := by nlinarith
  unfold alpha
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

theorem initialX_pos (K T : ℕ) [NeZero K] (i : Fin K) : 0 < initialX K T i := by
  have : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  unfold initialX; positivity

theorem initialX_mass (K T : ℕ) [NeZero K] (hT0 : 0 < T) : mass (initialX K T) < 1 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  unfold mass initialX
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  have : (0 : ℝ) < T := by exact_mod_cast hT0
  nlinarith

theorem mass_nonneg {K : ℕ} (x : Vec K) (hx : ∀ i, 0 < x i) : 0 ≤ mass x :=
  Finset.sum_nonneg fun i _ => (hx i).le

theorem launch_active {K T : ℕ} (s : State K T) (t : ℕ) (xi : EpochSeed T) (J : Dyad T) :
    J ∈ (launch s t xi).active ↔ J ∈ s.active ∨ (J ∈ dyadics T ∧ first J = t) := by
  simp only [launch, Finset.mem_union, Finset.mem_filter]

theorem launch_x {K T : ℕ} (s : State K T) (t : ℕ) (xi : EpochSeed T) (J : Dyad T) :
    (launch s t xi).x J = if J ∈ dyadics T ∧ first J = t then initialX K T else s.x J := by
  simp only [launch, Finset.mem_filter]

theorem launch_rates {K T : ℕ} (s : State K T) (t : ℕ) (xi : EpochSeed T) (J : Dyad T) :
    (launch s t xi).rates J =
      if J ∈ dyadics T ∧ first J = t then intervalRate K T s.epoch xi J else s.rates J := by
  simp only [launch, Finset.mem_filter]

theorem choose_facts {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T) (tau j t : ℕ)
    (xi : EpochSeed T) (s : State K T)
    (hs : StInv tau j (t - 1) xi s) (ht1 : 1 ≤ t) (htau : tau ≤ t) :
    let c := choose s t xi
    c.state.epoch = j ∧ c.state.q = s.q ∧ c.state.credit = s.credit ∧
    (∀ J, J ∈ c.state.active ↔ (J ∈ future T tau ∧ first J ≤ t ∧ t ≤ last J)) ∧
    (∀ J ∈ c.state.active, c.state.rates J = intervalRate K T j xi J) ∧
    (∀ J i, 0 < c.state.x J i) ∧ (∀ J, mass (c.state.x J) < 1) ∧
    alpha T * (c.state.active.card : ℝ) ≤ 1 / 2 ∧
    simplex c.p ∧ (∀ i, c.state.q i ≤ 2 * c.p i) ∧
    (c.main = false → ∀ i, alpha T * ∑ J ∈ c.state.active,
        ((1 - mass (c.state.x J)) * c.state.q i + c.state.x J i) ≤ c.p i) := by
  obtain ⟨hep, hq, hqlb, hact, hrate, hxpos, hxmass⟩ := hs
  intro c
  have hcs : c.state = launch s t xi := rfl
  have hcact : ∀ J, J ∈ c.state.active ↔ (J ∈ future T tau ∧ first J ≤ t ∧ t ≤ last J) := by
    intro J
    rw [hcs, launch_active, hact]
    simp only [future, Finset.mem_filter]
    have := first_le_last J
    constructor
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2⟩, by omega, by omega⟩
      · exact ⟨⟨h1, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases h : first J = t
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl ⟨⟨h1, h2⟩, by omega, by omega⟩
  have hxp : ∀ J i, 0 < c.state.x J i := by
    intro J i; rw [hcs, launch_x]; split_ifs
    · exact initialX_pos K T i
    · exact hxpos J i
  have hxm : ∀ J, mass (c.state.x J) < 1 := by
    intro J; rw [hcs, launch_x]; split_ifs
    · exact initialX_mass K T (by omega)
    · exact hxmass J
  have hcard : alpha T * (c.state.active.card : ℝ) ≤ 1 / 2 := by
    apply alpha_card_le hK hT
    intro J hJ
    rw [hcact] at hJ
    obtain ⟨hf, h1, h2⟩ := hJ
    exact ⟨(Finset.mem_filter.mp hf).1, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
  have hcq : c.state.q = s.q := rfl
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hqpos : ∀ i, 0 < s.q i := fun i => lt_of_lt_of_le (by positivity) (hqlb i)
  have halpha : 0 ≤ alpha T := by unfold alpha; positivity
  set A := c.state.active with hA
  set M := ∑ J ∈ A, mass (c.state.x J) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun J _ => mass_nonneg _ (hxp J)
  have hMc : M ≤ A.card := by
    have : M ≤ ∑ J ∈ A, (1 : ℝ) := Finset.sum_le_sum fun J _ => (hxm J).le
    simpa using this
  have hαM : alpha T * M ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hMc halpha) hcard
  have hpdef : c.p = if mainRound xi t then s.q else fun i =>
      (1 - alpha T * M) * s.q i + alpha T * ∑ J ∈ A, c.state.x J i := rfl
  have hmain : c.main = mainRound xi t := rfl
  refine ⟨?_, rfl, rfl, hcact, ?_, hxp, hxm, hcard, ?_, ?_, ?_⟩
  · rw [hcs]; exact hep
  · intro J hJ
    rw [hcs, launch_rates]
    split_ifs with h
    · rw [hep]
    · have hJ' : J ∈ s.active := by
        have := (launch_active s t xi J).mp (by rw [← hcs]; exact hJ)
        tauto
      exact hrate J hJ'
  · rw [hpdef]
    split_ifs with hb
    · exact hq
    · constructor
      · intro i
        have : 0 ≤ ∑ J ∈ A, c.state.x J i := Finset.sum_nonneg fun J _ => (hxp J i).le
        have := hqpos i
        have : 0 ≤ 1 - alpha T * M := by linarith
        positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, ← Finset.mul_sum, Finset.sum_comm]
        simp only [mass] at hM
        rw [← hM]; ring
  · intro i
    rw [hpdef, hcq]
    split_ifs with hb
    · linarith [hqpos i]
    · have : 0 ≤ ∑ J ∈ A, c.state.x J i := Finset.sum_nonneg fun J _ => (hxp J i).le
      nlinarith [hqpos i]
  · intro hb i
    rw [hmain] at hb
    rw [hpdef, if_neg (by simp [hb]), hcq, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : alpha T * (A.card : ℝ) ≤ 1 := by linarith
    have := hqpos i
    nlinarith

section upd
variable {K T : ℕ} (t : ℕ) (c : Choice K T) (obs : ℝ)

theorem update_epoch : (update false t c obs).epoch = c.state.epoch := by
  unfold update; rw [if_neg (by simp)]
theorem update_rates : (update false t c obs).rates = c.state.rates := by
  unfold update; rw [if_neg (by simp)]
theorem update_credit : (update false t c obs).credit = c.state.credit + creditSample c obs := by
  unfold update; rw [if_neg (by simp)]
theorem update_active :
    (update false t c obs).active = c.state.active.filter fun J => last J ≠ t := by
  unfold update; rw [if_neg (by simp)]
theorem update_q : (update false t c obs).q = if c.main then
    mainUpdate T c.state.q (mainEstimate c obs) (eta K T c.state.epoch) else c.state.q := by
  unfold update; rw [if_neg (by simp)]
theorem update_x : (update false t c obs).x = if c.main then c.state.x else fun J =>
    if J ∈ c.state.active then
      intervalUpdate (c.state.x J) c.state.q (estimate c obs J) (c.state.rates J)
    else c.state.x J := by
  unfold update; rw [if_neg (by simp)]
end upd

theorem mainUpdate_facts {K T : ℕ} [NeZero K] (hT1 : 1 ≤ T) (q loss : Vec K) (r : ℝ)
    (hq : ∀ i, 0 < q i) :
    simplex (mainUpdate T q loss r) ∧ ∀ i, 1 / ((K : ℝ) * T) ≤ mainUpdate T q loss r i := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hTpos : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hc : 0 ≤ 1 - 1 / (T : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hTpos
  have hpos := expUpdate_pos q loss r hq
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · unfold mainUpdate; have := hpos i; positivity
  · unfold mainUpdate
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, expUpdate_sum q loss r hq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  · unfold mainUpdate; have := hpos i; nlinarith

theorem intervalUpdate_facts {K : ℕ} [NeZero K] (x q loss : Vec K) (r : ℝ)
    (hx : ∀ i, 0 < x i) (hm : mass x < 1) :
    (∀ i, 0 < intervalUpdate x q loss r i) ∧ mass (intervalUpdate x q loss r) < 1 := by
  set y : Option (Fin K) → ℝ := fun a => match a with
    | none => dot q loss
    | some i => loss i
  have hc : ∀ a, 0 < complete x a := by
    intro a; cases a with
    | none => simp only [complete]; linarith
    | some i => exact hx i
  have heq : ∀ i, intervalUpdate x q loss r i = expUpdate (complete x) y r (some i) := fun i => rfl
  refine ⟨fun i => by rw [heq]; exact expUpdate_pos _ _ _ hc _, ?_⟩
  unfold mass
  simp_rw [heq]
  have hs := expUpdate_sum (complete x) y r hc
  rw [Fintype.sum_option] at hs
  have := expUpdate_pos (complete x) y r hc none
  linarith

theorem update_inv {K T : ℕ} [NeZero K] (hT1 : 1 ≤ T) (tau j t : ℕ) (xi : EpochSeed T)
    (c : Choice K T) (obs : ℝ)
    (hep : c.state.epoch = j) (hq : simplex c.state.q)
    (hqlb : ∀ i, 1 / ((K : ℝ) * T) ≤ c.state.q i)
    (hact : ∀ J, J ∈ c.state.active ↔ (J ∈ future T tau ∧ first J ≤ t ∧ t ≤ last J))
    (hrate : ∀ J ∈ c.state.active, c.state.rates J = intervalRate K T j xi J)
    (hxp : ∀ J i, 0 < c.state.x J i) (hxm : ∀ J, mass (c.state.x J) < 1) :
    StInv tau j t xi (update false t c obs) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hqpos : ∀ i, 0 < c.state.q i := fun i => lt_of_lt_of_le (by positivity) (hqlb i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [update_epoch]; exact hep
  · rw [update_q]; split_ifs
    · exact (mainUpdate_facts hT1 _ _ _ hqpos).1
    · exact hq
  · rw [update_q]; split_ifs
    · exact (mainUpdate_facts hT1 _ _ _ hqpos).2
    · exact hqlb
  · intro J
    rw [update_active, Finset.mem_filter, hact]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, by omega⟩
  · intro J hJ
    rw [update_active, Finset.mem_filter] at hJ
    rw [update_rates]; exact hrate J hJ.1
  · intro J i
    rw [update_x]
    by_cases hm : c.main = true
    · simp only [hm, if_true]; exact hxp J i
    · simp only [hm, Bool.false_eq_true, if_false]
      split_ifs
      · exact (intervalUpdate_facts _ _ _ _ (hxp J) (hxm J)).1 i
      · exact hxp J i
  · intro J
    rw [update_x]
    by_cases hm : c.main = true
    · simp only [hm, if_true]; exact hxm J
    · simp only [hm, Bool.false_eq_true, if_false]
      split_ifs
      · exact (intervalUpdate_facts _ _ _ _ (hxp J) (hxm J)).2
      · exact hxm J

theorem first_pos {T : ℕ} (J : Dyad T) : 1 ≤ first J := by unfold first; omega

theorem stateAfter_inv {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (j tau : ℕ) (htau : 1 ≤ tau) (xi : EpochSeed T) (n : ℕ) :
    StInv tau j n xi (stateAfter ell (fun _ => xi) false tau j n) ∧
      (stateAfter ell (fun _ => xi) false tau j n).credit = continuationCredit ell j tau xi n := by
  have hT1 : 1 ≤ T := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hTpos : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  induction n with
  | zero =>
    refine ⟨⟨rfl, ⟨fun i => ?_, ?_⟩, fun i => ?_, fun J => ?_, fun J hJ => ?_,
      fun J i => initialX_pos K T i, fun J => initialX_mass K T (by omega)⟩, ?_⟩
    · show (0 : ℝ) ≤ 1 / (K : ℝ); positivity
    · show ∑ _i : Fin K, 1 / (K : ℝ) = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · show 1 / ((K : ℝ) * T) ≤ 1 / (K : ℝ)
      apply one_div_le_one_div_of_le hKpos; nlinarith
    · show J ∈ (∅ : Finset (Dyad T)) ↔ _
      have := first_pos J
      simp only [Finset.notMem_empty, false_iff]; omega
    · exact absurd hJ (Finset.notMem_empty J)
    · show (0 : ℝ) = _
      unfold continuationCredit
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ n ih =>
    obtain ⟨hinv, hcr⟩ := ih
    rw [stateAfter_succ]
    split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv
        refine ⟨h1, h2, h3, fun J => ?_, h5, h6, h7⟩
        rw [h4]
        simp only [future, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, h⟩, h', _⟩; omega
        · rintro ⟨⟨_, h⟩, h', _⟩; omega
      · rw [hcr]; unfold continuationCredit
        rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
    · have hn : n + 1 - 1 = n := rfl
      have hcf := choose_facts hK hT tau j (n + 1) xi
        (stateAfter ell (fun _ => xi) false tau j n) hinv (by omega) (by omega)
      obtain ⟨hep, hq, hcredit, hact, hrate, hxp, hxm, -, -, -, -⟩ := hcf
      have hep' : (stateAfter ell (fun _ => xi) false tau j n).epoch = j := hinv.1
      refine ⟨update_inv hT1 tau j (n + 1) xi _ _ (by rw [hep]) (by rw [hq]; exact hinv.2.1)
        (by rw [hq]; exact hinv.2.2.1) hact hrate hxp hxm, ?_⟩
      rw [update_credit, hcredit, hcr]
      unfold continuationCredit
      rw [Finset.sum_Icc_succ_top (by omega)]
      rfl

theorem final {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (t : ℕ) (ht : t ∈ Finset.Icc tau T) :
    let c := cont ell j tau xi t
    c.state.epoch = j ∧ c.main = mainRound xi t ∧
      simplex c.state.q ∧ (∀ i, 1 / ((K : ℝ) * T) ≤ c.state.q i) ∧
      simplex c.p ∧ (∀ i, c.state.q i ≤ 2 * c.p i) ∧
      (∀ J, J ∈ c.state.active ↔ (J ∈ future T tau ∧ first J ≤ t ∧ t ≤ last J)) ∧
      (∀ J ∈ c.state.active, c.state.rates J = intervalRate K T j xi J) ∧
      (∀ J i, 0 < c.state.x J i) ∧ (∀ J, mass (c.state.x J) < 1) ∧
      alpha T * (c.state.active.card : ℝ) ≤ 1 / 2 ∧
      (c.main = false → ∀ i, alpha T * ∑ J ∈ c.state.active,
          ((1 - mass (c.state.x J)) * c.state.q i + c.state.x J i) ≤ c.p i) ∧
      c.state.credit = continuationCredit ell j tau xi (t - 1) ∧
      |creditSample c (ell t c.arm)| ≤ 1 := by
  intro c
  rw [Finset.mem_Icc] at htau ht
  obtain ⟨hinv, hcr⟩ := stateAfter_inv hK hT ell j tau htau.1 xi (t - 1)
  have hcf := choose_facts hK hT tau j t xi _ hinv (by omega) ht.1
  have hc : c = choose (stateAfter ell (fun _ => xi) false tau j (t - 1)) t xi := rfl
  rw [← hc] at hcf
  obtain ⟨hep, hq, hcredit, hact, hrate, hxp, hxm, hcard, hp, hqp, hch⟩ := hcf
  have hqs : simplex c.state.q := by rw [hq]; exact hinv.2.1
  have hqlb : ∀ i, 1 / ((K : ℝ) * T) ≤ c.state.q i := by rw [hq]; exact hinv.2.2.1
  refine ⟨hep, rfl, hqs, hqlb, hp, hqp, hact, hrate, hxp, hxm, hcard, hch,
    by rw [hcredit, hcr], ?_⟩
  -- credit sample bound
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hobs := hell t (Finset.mem_Icc.mpr ⟨by omega, ht.2⟩) c.arm
  rw [Set.mem_Icc] at hobs
  unfold creditSample
  split_ifs
  · simp
  · set a := c.arm
    have hqa : 0 < c.state.q a := lt_of_lt_of_le (by positivity) (hqlb a)
    have hpa : 0 < c.p a := by linarith [hqp a]
    have h1 : c.state.q a / c.p a ≤ 2 := by rw [div_le_iff₀ hpa]; linarith [hqp a]
    have h2 : 0 < c.state.q a / c.p a := div_pos hqa hpa
    rw [abs_mul, abs_of_nonneg hobs.1]
    have : |c.state.q a / c.p a - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc ell t a * |c.state.q a / c.p a - 1| ≤ 1 * 1 :=
          mul_le_mul hobs.2 this (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end SwitchingRegret.Dyadic.Inv

open SwitchingRegret.Dyadic in
theorem solution {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (t : ℕ) (ht : t ∈ Finset.Icc tau T) :
    let c := cont ell j tau xi t
    c.state.epoch = j ∧ c.main = mainRound xi t ∧
      simplex c.state.q ∧ (∀ i, 1 / ((K : ℝ) * T) ≤ c.state.q i) ∧
      simplex c.p ∧ (∀ i, c.state.q i ≤ 2 * c.p i) ∧
      (∀ J, J ∈ c.state.active ↔ (J ∈ future T tau ∧ first J ≤ t ∧ t ≤ last J)) ∧
      (∀ J ∈ c.state.active, c.state.rates J = intervalRate K T j xi J) ∧
      (∀ J i, 0 < c.state.x J i) ∧ (∀ J, mass (c.state.x J) < 1) ∧
      alpha T * (c.state.active.card : ℝ) ≤ 1 / 2 ∧
      (c.main = false → ∀ i, alpha T * ∑ J ∈ c.state.active,
          ((1 - mass (c.state.x J)) * c.state.q i + c.state.x J i) ≤ c.p i) ∧
      c.state.credit = continuationCredit ell j tau xi (t - 1) ∧
      |creditSample c (ell t c.arm)| ≤ 1 :=
  SwitchingRegret.Dyadic.Inv.final hK hT ell hell j tau hj htau xi t ht
