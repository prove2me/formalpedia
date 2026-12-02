-- Prove2me | solution 1 for GIGnBounds.Tail.corollary_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:42:57.458497+00:00
-- url     : https://prove2.me/submissions/fabd8c78-6d73-4a00-857b-7a426d46da91

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_03.hex_16.Thm_GIGnBounds_Tail_renewal_measure_identity
import Theorems.hex_91.hex_c4.Thm_GIGnBounds_Tail_maximal_mz

open MeasureTheory ProbabilityTheory Real

namespace GIGnBounds.Tail
namespace C13Aux

lemma exp_neg_le (y : ℝ) (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 := by
  have h1 : 1 + y ≤ exp y := by linarith [add_one_le_exp y]
  have hpos : 0 < 1 + y := by linarith
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (1 + y)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - y + y ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith [mul_nonneg hy (sq_nonneg y)]

lemma exp_le_quad (x : ℝ) : exp x ≤ 1 + x + x ^ 2 * exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total 1 x with h1 | h1
    · have : exp x ≤ x ^ 2 * exp x := le_mul_of_one_le_left (exp_pos x).le (by nlinarith)
      linarith
    · have h := add_one_le_exp (-x)
      have h2 : exp x * (1 - x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h (exp_pos x).le
        rw [← exp_add] at this; simp at this; linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 1 + x), exp_pos x]
  · rw [abs_of_nonpos hx]
    have h := exp_neg_le (-x) (by linarith)
    rw [neg_neg] at h
    have : x ^ 2 ≤ x ^ 2 * exp (-x) :=
      le_mul_of_one_le_right (sq_nonneg x) (one_le_exp (by linarith))
    nlinarith

lemma e_mul_le_exp (x : ℝ) : exp 1 * x ≤ exp x := by
  have h := add_one_le_exp (x - 1)
  have : exp x = exp 1 * exp (x - 1) := by rw [← exp_add]; ring_nf
  rw [this]
  nlinarith [exp_pos 1]

/-- the key termwise estimate for the layer-cake sum -/
lemma term_bound (ε a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (ha : 0 ≤ a) (ha' : a ≤ ε / 4) (j : ℕ) :
    (2 * j + 1 + a * (j : ℝ) ^ 2) * exp (a * (j + 1)) * (1 - ε) ^ j ≤
      16 / ε * exp (-(ε / 2)) ^ j := by
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : 2 * (j : ℝ) ≤ 2 / (exp 1 * δ) * exp (δ * j) := by
    have := e_mul_le_exp (δ * j)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [exp_pos 1]
  have e2 : a * (j : ℝ) ^ 2 ≤ 4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by
    have h := e_mul_le_exp (δ * j / 2)
    have h' : (exp 1 * (δ * j / 2)) ^ 2 ≤ exp (δ * j / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [← exp_nat_mul] at h'
    have : (2 : ℕ) * (δ * j / 2) = δ * j := by push_cast; ring
    rw [this] at h'
    have hj2 : δ * (j : ℝ) ^ 2 ≤ 4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by
      calc δ * (j : ℝ) ^ 2 = 4 / (exp 1 ^ 2 * δ) * (exp 1 * (δ * j / 2)) ^ 2 := by
            field_simp; ring
        _ ≤ 4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by gcongr
    calc a * (j : ℝ) ^ 2 ≤ δ * (j : ℝ) ^ 2 := by gcongr
      _ ≤ _ := hj2
  have e3 : (1 : ℝ) ≤ exp (δ * j) := one_le_exp (by positivity)
  have hexp1 : (27 : ℝ) / 10 ≤ exp 1 := by
    have := exp_one_gt_d9; linarith
  have e4 : 2 / (exp 1 * δ) + 4 / (exp 1 ^ 2 * δ) + 1 ≤ 2 / δ := by
    have h1 : 2 / (exp 1 * δ) ≤ 2 / (27 / 10 * δ) := by gcongr
    have h2 : 4 / (exp 1 ^ 2 * δ) ≤ 4 / ((27 / 10) ^ 2 * δ) := by gcongr
    have h3 : (1 : ℝ) ≤ 1 / (16 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have i1 : 2 / (27 / 10 * δ) = 20 / 27 * (1 / δ) := by field_simp; ring
    have i2 : 4 / ((27 / 10) ^ 2 * δ) = 400 / 729 * (1 / δ) := by field_simp; ring
    have i3 : 1 / (16 * δ) = 1 / 16 * (1 / δ) := by field_simp
    have i4 : 2 / δ = 2 * (1 / δ) := by ring
    have hp : 0 < 1 / δ := by positivity
    rw [i1] at h1; rw [i2] at h2; rw [i3] at h3; rw [i4]
    linarith
  have hpoly : 2 * (j : ℝ) + 1 + a * (j : ℝ) ^ 2 ≤ 2 / δ * exp (δ * j) := by
    calc 2 * (j : ℝ) + 1 + a * (j : ℝ) ^ 2 ≤ 2 / (exp 1 * δ) * exp (δ * j) + exp (δ * j) +
          4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by linarith
      _ = (2 / (exp 1 * δ) + 4 / (exp 1 ^ 2 * δ) + 1) * exp (δ * j) := by ring
      _ ≤ 2 / δ * exp (δ * j) := by gcongr
  have hgeo : (1 - ε) ^ j ≤ exp (-ε) ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    linarith [add_one_le_exp (-ε)]
  have hea : exp a ≤ 2 := by
    have : exp a ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith)
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have := exp_one_lt_d9
      have h' : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    linarith
  calc (2 * j + 1 + a * (j : ℝ) ^ 2) * exp (a * (j + 1)) * (1 - ε) ^ j
      ≤ (2 / δ * exp (δ * j)) * (exp a * exp (a * j)) * exp (-ε) ^ j := by
        rw [show a * ((j : ℝ) + 1) = a + a * j by ring, exp_add]
        have hA : 0 ≤ 2 * (j : ℝ) + 1 + a * (j : ℝ) ^ 2 :=
          add_nonneg (by positivity) (mul_nonneg ha (sq_nonneg _))
        apply mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity)) hgeo
          (pow_nonneg (by linarith) j) (by positivity)
    _ ≤ (2 / δ * exp (δ * j)) * (2 * exp (a * j)) * exp (-ε) ^ j := by gcongr
    _ = 16 / ε * exp ((δ + a - ε) * j) := by
        rw [← exp_nat_mul, hδ]
        rw [show (16 : ℝ) / ε = 2 / (ε / 4) * 2 by field_simp; norm_num]
        rw [show ((ε / 4 + a - ε) * j) = ε / 4 * j + a * j + (j : ℝ) * -ε by ring, exp_add, exp_add]
        ring
    _ ≤ 16 / ε * exp (-(ε / 2)) ^ j := by
        rw [← exp_nat_mul]
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        nlinarith [hj0, ha']

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]



variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma good_single (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS) :
    ∀ᵐ ω ∂P, 0 < Y none ω ∧ (∀ j, 0 ≤ Y (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, Y (some j) ω := by
  have ha : ∀ᵐ ω ∂P, 0 < Y none ω := by
    rw [ae_iff]
    have : {ω | ¬ 0 < Y none ω} = Y none ⁻¹' Set.Iic 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY none) measurableSet_Iic, h0]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hb : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ Y (some j) ω} = Y (some j) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hindX : iIndepFun (fun j : ℕ => Y (some j)) P :=
    hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
  have hc : ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ Y (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), Y (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hindX.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (Y (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ha, hb, hc] with ω hω1 hω2 hω3
  refine ⟨hω1, hω2, fun t => ?_⟩
  have hfin := diverge _ hω2 ε hε hω3 0 t
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hcon
  have : N + 1 ∈ {k : ℕ | 0 + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    simp only [Set.mem_ofPred_eq, zero_add]; exact not_lt.mp hcon
  have := hN this; omega


lemma measurable_natCard' {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount' {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => eqCount (R ω) (fun j => X j ω) t) := by
  unfold eqCount
  apply measurable_natCard' (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const

lemma eqCount_eq_of' (R : ℝ) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (t : ℝ) (K : ℕ)
    (h1 : t < R + ∑ j ∈ Finset.range K, X j) (h2 : ∀ m < K, R + ∑ j ∈ Finset.range m, X j ≤ t) :
    eqCount R X t = K := by
  unfold eqCount
  have : {k : ℕ | R + ∑ j ∈ Finset.range k, X j ≤ t} = Set.Iio K := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hk; by_contra hc
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
        (fun i _ _ => hX i) (f := X)
      linarith
    · exact h2 k
  have h' : Nat.card {k : ℕ // R + ∑ j ∈ Finset.range k, X j ≤ t} = Nat.card (Set.Iio K) := by
    rw [← this]; rfl
  rw [h']; simp

/-- the renewal sequence seen from time `a`: residual time to the next renewal, then the
subsequent intervals -/

lemma count_lt_iff (R : ℝ) (X : ℕ → ℝ) (hR : 0 ≤ R) (hX : ∀ j, 0 ≤ X j)
    (hdiv : ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, X j) (t : ℝ) (k : ℕ) :
    k < eqCount R X t ↔ R + ∑ j ∈ Finset.range k, X j ≤ t := by
  classical
  have hex : ∃ K, t < R + ∑ j ∈ Finset.range K, X j := by
    obtain ⟨K, hK⟩ := hdiv t; exact ⟨K, by linarith⟩
  have heq : eqCount R X t = Nat.find hex := by
    apply eqCount_eq_of' R X hX t _ (Nat.find_spec hex)
    intro m hm; exact not_lt.mp (Nat.find_min hex hm)
  rw [heq]
  constructor
  · intro hk; exact not_lt.mp (Nat.find_min hex hk)
  · intro hk; by_contra hc
    have h1 := Nat.find_spec hex
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
      (fun i _ _ => hX i) (f := X)
    linarith

lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have := exp_one_lt_d9
  have h' : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

lemma integrable_sq (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) :
    Integrable (fun x : ℝ => x ^ 2) μS := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg x)]
  exact hS2

lemma m2_ge_one (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) : 1 ≤ ∫ x, x ^ 2 ∂μS := by
  have hi2 := integrable_sq hS2
  have hi1 := hS.integrable
  have h : 0 ≤ ∫ x, (x ^ 2 - 2 * x + 1) ∂μS := by
    apply integral_nonneg; intro x
    show (0:ℝ) ≤ x ^ 2 - 2 * x + 1
    nlinarith [sq_nonneg (x - 1)]
  rw [integral_add (f := fun x => x ^ 2 - 2 * x) (g := fun _ => (1:ℝ))
    (hi2.sub (hi1.const_mul 2)) (integrable_const _),
    integral_sub (f := fun x => x ^ 2) (g := fun x => 2 * x) hi2 (hi1.const_mul 2),
    integral_const_mul] at h
  unfold mean at hS1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  rw [hS1] at h; linarith

lemma exp_moment (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∫⁻ x, ENNReal.ofReal (exp (-θ * x)) ∂μS ≤
      ENNReal.ofReal (1 - θ + θ ^ 2 * ∫ x, x ^ 2 ∂μS) := by
  have hi2 := integrable_sq hS2
  have hi1 := hS.integrable
  have hnn : ∀ᵐ x ∂μS, 0 ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
    rw [this]; exact hS.nonneg
  have hint : Integrable (fun x : ℝ => 1 - θ * x + θ ^ 2 * x ^ 2) μS :=
    ((integrable_const _).sub (hi1.const_mul θ)).add (hi2.const_mul _)
  calc ∫⁻ x, ENNReal.ofReal (exp (-θ * x)) ∂μS
      ≤ ∫⁻ x, ENNReal.ofReal (1 - θ * x + θ ^ 2 * x ^ 2) ∂μS := by
        apply lintegral_mono_ae
        filter_upwards [hnn] with x hx
        apply ENNReal.ofReal_le_ofReal
        have := exp_neg_le (θ * x) (mul_nonneg hθ hx)
        rw [neg_mul]; nlinarith [this]
    _ = ENNReal.ofReal (∫ x, (1 - θ * x + θ ^ 2 * x ^ 2) ∂μS) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact Filter.Eventually.of_forall fun x => by
          show (0:ℝ) ≤ 1 - θ * x + θ ^ 2 * x ^ 2
          nlinarith [sq_nonneg (θ * x - 1 / 2)]
    _ = ENNReal.ofReal (1 - θ + θ ^ 2 * ∫ x, x ^ 2 ∂μS) := by
        congr 1
        rw [integral_add (f := fun x => 1 - θ * x) (g := fun x => θ ^ 2 * x ^ 2)
          ((integrable_const _).sub (hi1.const_mul θ)) (hi2.const_mul _),
          integral_sub (f := fun _ => (1:ℝ)) (g := fun x => θ * x) (integrable_const _)
            (hi1.const_mul θ), integral_const_mul, integral_const_mul]
        unfold mean at hS1
        simp [hS1]

lemma eqLaw_Iic_le (hrate : rate μS = 1) (t : ℝ) (ht : 0 ≤ t) :
    eqLaw μS (Set.Iic t) ≤ ENNReal.ofReal t := by
  unfold eqLaw
  rw [withDensity_apply _ measurableSet_Iic]
  calc ∫⁻ z in Set.Iic t, ENNReal.ofReal (rate μS * (μS (Set.Ioi z)).toReal)
        ∂(volume.restrict (Set.Ioi 0))
      ≤ ∫⁻ z in Set.Iic t, 1 ∂(volume.restrict (Set.Ioi 0)) := by
        apply lintegral_mono; intro z
        dsimp only
        rw [hrate, one_mul]
        apply ENNReal.ofReal_le_of_le_toReal
        simp only [ENNReal.toReal_one]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    _ = ENNReal.ofReal t := by
        rw [setLIntegral_one, Measure.restrict_apply measurableSet_Iic]
        rw [show Set.Iic t ∩ Set.Ioi (0:ℝ) = Set.Ioc 0 t by ext; simp [and_comm]]
        simp

section main
variable (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
  (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
include hS hY hind h0 h1

lemma layer (t : ℝ) (f : ℕ → ENNReal) :
    ∫⁻ ω, ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t), f k ∂P =
      ∑' k, f k * P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
  have hg := good_single hS Y hY hind h0 h1
  have hT : ∀ k, Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY (some j))
  have hset : ∀ k, MeasurableSet {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} :=
    fun k => measurableSet_le (hT k) measurable_const
  calc ∫⁻ ω, ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t), f k ∂P
      = ∫⁻ ω, ∑' k, f k *
          {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t}.indicator 1 ω ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hg] with ω hω
        have hc := count_lt_iff (Y none ω) (fun j => Y (some j) ω) hω.1.le hω.2.1 hω.2.2 t
        rw [tsum_eq_sum (s := Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t))]
        · apply Finset.sum_congr rfl; intro k hk
          rw [Finset.mem_range, hc] at hk
          rw [Set.indicator_of_mem (by exact hk), Pi.one_apply, mul_one]
        · intro k hk
          rw [Finset.mem_range, hc] at hk
          rw [Set.indicator_of_notMem (by exact hk), mul_zero]
    _ = ∑' k, f k * P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
        rw [lintegral_tsum (fun k => ((measurable_one.indicator (hset k)).const_mul _).aemeasurable)]
        congr 1; funext k
        rw [lintegral_const_mul _ (measurable_one.indicator (hset k)), lintegral_indicator_one (hset k)]

lemma mean_count (hS1 : mean μS = 1) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ ω, ((eqCount (Y none ω) (fun j => Y (some j) ω) t : ℕ) : ENNReal) ∂P = ENNReal.ofReal t := by
  have hrate : rate μS = 1 := by unfold rate; rw [hS1]; norm_num
  have hT : ∀ k, Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY (some j))
  have e1 : ∀ ω, ((eqCount (Y none ω) (fun j => Y (some j) ω) t : ℕ) : ENNReal) =
      ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t), (1 : ENNReal) := by
    intro ω; simp
  simp_rw [e1]
  rw [layer hS Y hY hind h0 h1 t (fun _ => 1)]
  have hR := renewal_measure_identity μS hS Ω P Y hY hind h0 h1 ((Set.Iic t).indicator 1)
    (measurable_one.indicator measurableSet_Iic)
  have e2 : ∀ k, ∫⁻ ω, (Set.Iic t).indicator 1
      (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    intro k
    rw [← lintegral_indicator_one (measurableSet_le (hT k) measurable_const)]
    congr 1
  simp_rw [e2] at hR
  simp only [one_mul]
  rw [hR, hrate, ENNReal.ofReal_one, one_mul, lintegral_indicator_one measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rw [show Set.Iic t ∩ Set.Ioi (0:ℝ) = Set.Ioc 0 t by ext; simp [and_comm]]
  simp

end main


lemma rate_nonneg {μS : Measure ℝ} (hS : IsTimeLaw μS) : 0 ≤ rate μS := by
  unfold rate mean; exact inv_nonneg.mpr hS.mean_pos.le

lemma lintegral_eqLaw {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ r, f r ∂(eqLaw μS) = ENNReal.ofReal (rate μS) * ∫⁻ x, (∫⁻ r in Set.Ioc 0 x, f r) ∂μS := by
  have hdm : Measurable (fun z : ℝ => μS (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  have hden : (fun z => ENNReal.ofReal (rate μS * (μS (Set.Ioi z)).toReal)) =
      fun z => ENNReal.ofReal (rate μS) * μS (Set.Ioi z) := by
    funext z; rw [ENNReal.ofReal_mul (rate_nonneg hS), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  unfold eqLaw
  rw [hden, lintegral_withDensity_eq_lintegral_mul _
    (by exact measurable_const.mul hdm : Measurable (fun z => ENNReal.ofReal (rate μS) * μS (Set.Ioi z))) hf]
  simp only [Pi.mul_apply]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul (ENNReal.ofReal (rate μS)) (f := fun a => μS (Set.Ioi a) * f a) (hdm.mul hf)]
  congr 1
  have h1 : ∀ z, μS (Set.Ioi z) * f z = ∫⁻ x, (Set.Ioi z).indicator (fun _ => f z) x ∂μS := by
    intro z; rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, mul_comm]
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr; intro x
    have h2 : ∀ z, (Set.Ioi z).indicator (fun _ => f z) x = (Set.Iio x).indicator f z := by
      intro z; by_cases h : z < x <;> simp [Set.indicator, h]
    simp_rw [h2]
    rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  · have : Function.uncurry (fun z x => (Set.Ioi z).indicator (fun _ => f z) x) =
        fun q : ℝ × ℝ => if q.1 < q.2 then f q.1 else 0 := by
      funext q; simp [Set.indicator, Function.uncurry]
    rw [this]
    exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hf.comp measurable_fst) measurable_const).aemeasurable


section c13a
variable (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
  (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
include hS hY hind h0 h1

lemma tail_gen (θ q : ℝ) (hθ : 0 ≤ θ)
    (hq : ∫⁻ x, ENNReal.ofReal (exp (-θ * x)) ∂μS ≤ ENNReal.ofReal q) (t : ℝ) (k : ℕ) :
    P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} ≤
      ENNReal.ofReal (exp (θ * t)) * ENNReal.ofReal q ^ k := by
  have hg := good_single hS Y hY hind h0 h1
  set Z : ℕ → Ω → ENNReal := fun j ω => ENNReal.ofReal (exp (-θ * Y (some j) ω)) with hZdef
  have hZm : ∀ j, Measurable (Z j) := fun j => by
    simp only [hZdef]; exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hZ : iIndepFun Z P := by
    have h' : iIndepFun (fun j : ℕ => Y (some j)) P :=
      hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
    exact h'.comp (fun _ x => ENNReal.ofReal (exp (-θ * x))) (fun _ => by fun_prop)
  have hT : Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    (hY none).add (Finset.measurable_sum _ fun j _ => hY (some j))
  calc P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t}
      = ∫⁻ ω, {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t}.indicator 1 ω ∂P :=
        (lintegral_indicator_one (measurableSet_le hT measurable_const)).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (exp (θ * t)) * (∏ j ∈ Finset.range k, Z j ω) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hg] with ω hω
        by_cases hin : Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t
        · rw [Set.indicator_of_mem (by exact hin), Pi.one_apply]
          simp only [hZdef]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← ENNReal.ofReal_mul
              (exp_pos _).le, ← exp_sum, ← exp_add, ENNReal.one_le_ofReal]
          apply one_le_exp
          rw [← Finset.mul_sum]; nlinarith [hω.1]
        · rw [Set.indicator_of_notMem (by exact hin)]; exact bot_le
    _ = ENNReal.ofReal (exp (θ * t)) * ∏ j ∈ Finset.range k, ∫⁻ ω, Z j ω ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_prod _ fun j _ => hZm j),
          lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hZ hZm]
    _ ≤ ENNReal.ofReal (exp (θ * t)) * ENNReal.ofReal q ^ k := by
        gcongr
        calc ∏ j ∈ Finset.range k, ∫⁻ ω, Z j ω ∂P ≤ ∏ j ∈ Finset.range k, ENNReal.ofReal q := by
              apply Finset.prod_le_prod'; intro j _
              simp only [hZdef]
              rw [← lintegral_map (f := fun x => ENNReal.ofReal (exp (-θ * x))) (by fun_prop)
                (hY (some j)), h1 j]
              exact hq
          _ = ENNReal.ofReal q ^ k := by simp

end c13a

lemma ae_nonneg (hS : IsTimeLaw μS) : ∀ᵐ x ∂μS, 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [this]; exact hS.nonneg

lemma lintegral_rpow_eq (hS : IsTimeLaw μS) (r : ℝ) (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤) :
    Integrable (fun x : ℝ => x ^ r) μS ∧
      ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS = ENNReal.ofReal (∫ x, x ^ r ∂μS) := by
  have hnn := ae_nonneg hS
  have hm : Measurable (fun x : ℝ => x ^ r) := by fun_prop
  have hint : Integrable (fun x : ℝ => x ^ r) μS := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact hSr
    · filter_upwards [hnn] with x hx; exact rpow_nonneg hx r
  refine ⟨hint, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [hnn] with x hx; exact rpow_nonneg hx r

lemma eqLaw_moment (hS : IsTimeLaw μS) (hrate : rate μS = 1) (r : ℝ) (hr : 1 ≤ r) :
    ∫⁻ z, ENNReal.ofReal (z ^ (r - 1)) ∂(eqLaw μS) ≤ ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS := by
  rw [lintegral_eqLaw hS _ (by fun_prop), hrate, ENNReal.ofReal_one, one_mul]
  apply lintegral_mono; intro x
  dsimp only
  rcases lt_or_ge x 0 with hx | hx
  · rw [Set.Ioc_eq_empty (by linarith)]; simp
  · have hint : IntegrableOn (fun z : ℝ => z ^ (r - 1)) (Set.Ioc 0 x) := by
      have : ContinuousOn (fun z : ℝ => z ^ (r - 1)) (Set.Icc 0 x) :=
        continuousOn_id.rpow_const fun z _ => Or.inr (by linarith)
      exact (this.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · apply ENNReal.ofReal_le_ofReal
      rw [← intervalIntegral.integral_of_le hx, integral_rpow (Or.inl (by linarith))]
      rw [show r - 1 + 1 = r by ring, zero_rpow (by linarith), sub_zero]
      have hxr : 0 ≤ x ^ r := rpow_nonneg hx r
      rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun z hz => rpow_nonneg hz.1.le _


lemma pow3 (a b c r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 1 ≤ r) :
    (a + b + c) ^ r ≤ 3 ^ (r - 1) * (a ^ r + b ^ r + c ^ r) := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 3)) (fun _ => 1 / 3)
    ![a, b, c] (fun _ _ => by norm_num) (by simp)
    (fun i _ => by fin_cases i <;> simp [ha, hb, hc]) hr
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [show 1 / 3 * a + 1 / 3 * b + 1 / 3 * c = (a + b + c) / 3 by ring,
    div_rpow (by positivity) (by norm_num)] at h
  have h3 : (0:ℝ) < 3 ^ r := by positivity
  rw [div_le_iff₀ h3] at h
  have e : (3:ℝ) ^ r = 3 ^ (r - 1) * 3 := by
    rw [← rpow_add_one (by norm_num)]; ring_nf
  rw [e] at h
  nlinarith [h]

lemma det_bound (R t : ℝ) (X : ℕ → ℝ) (hR : 0 < R) (hX : ∀ j, 0 ≤ X j)
    (hdiv : ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, X j) (ht : 0 ≤ t) (K : ℕ)
    (hN : eqCount R X t ≤ K) :
    |(eqCount R X t : ℝ) - t| ≤ 1 + min R t + (Finset.range (K + 1)).sup'
      Finset.nonempty_range_add_one (fun k => |∑ j ∈ Finset.range k, (X j - 1)|) := by
  set N := eqCount R X t with hNdef
  have hc := count_lt_iff R X hR.le hX hdiv t
  set M := (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |∑ j ∈ Finset.range k, (X j - 1)|) with hM
  have hsup : ∀ k ≤ K, |∑ j ∈ Finset.range k, (X j - 1)| ≤ M := fun k hk =>
    Finset.le_sup' (fun k => |∑ j ∈ Finset.range k, (X j - 1)|) (Finset.mem_range.mpr (by omega))
  have hD : ∀ k, ∑ j ∈ Finset.range k, (X j - 1) = ∑ j ∈ Finset.range k, X j - k := by
    intro k; rw [Finset.sum_sub_distrib]; simp
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hsup 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have h1 : ¬ (R + ∑ j ∈ Finset.range 0, X j ≤ t) := by
      rw [← hc 0]; omega
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, not_le] at h1
    rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg ht, min_eq_right h1.le]
    linarith
  · obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hTn : R + ∑ j ∈ Finset.range n, X j ≤ t := (hc n).mp (by omega)
    have hTn1 : t < R + ∑ j ∈ Finset.range (n + 1), X j := by
      by_contra hh; push Not at hh
      have := (hc (n + 1)).mpr hh; omega
    have hσ : 0 ≤ ∑ j ∈ Finset.range n, X j := Finset.sum_nonneg fun j _ => hX j
    have hRt : R ≤ t := by linarith
    rw [min_eq_left hRt]
    have hb1 := hsup n (by omega)
    have hb2 := hsup (n + 1) (by omega)
    rw [hD] at hb1 hb2
    rw [hn]; push_cast
    have a1 := le_abs_self (∑ j ∈ Finset.range n, X j - n)
    have a2 := neg_abs_le (∑ j ∈ Finset.range n, X j - n)
    have a3 := le_abs_self (∑ j ∈ Finset.range (n + 1), X j - ((n + 1 : ℕ) : ℝ))
    push_cast at a3 hb2
    rw [abs_le]; constructor <;> linarith

lemma tel (r : ℝ) (hr : 0 < r) (K N : ℕ) (hKN : K ≤ N) :
    ∑ j ∈ Finset.range N, (if K ≤ j then ((j : ℝ) + 1) ^ r - (j : ℝ) ^ r else 0) =
      (N : ℝ) ^ r - (K : ℝ) ^ r := by
  induction N, hKN using Nat.le_induction with
  | base =>
    rw [sub_self]; apply Finset.sum_eq_zero; intro j hj
    rw [if_neg (by simp at hj; omega)]
  | succ N hKN ih =>
    rw [Finset.sum_range_succ, ih, if_pos hKN]; push_cast; ring


lemma geom_inv_le' (u : ℝ) (hu : 0 < u) : (1 - exp (-u))⁻¹ ≤ 1 + 1 / u := by
  have h1 : exp (-u) ≤ (1 + u)⁻¹ := by
    rw [exp_neg]; exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp u])
  have h2 : u / (1 + u) ≤ 1 - exp (-u) := by
    have : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp; ring
    rw [this]; linarith
  have h3 : 0 < u / (1 + u) := by positivity
  calc (1 - exp (-u))⁻¹ ≤ (u / (1 + u))⁻¹ := inv_anti₀ h3 h2
    _ = 1 + 1 / u := by field_simp; ring

lemma bern (r : ℝ) (hr : 1 ≤ r) (j : ℕ) :
    ((j : ℝ) + 1) ^ r - (j : ℝ) ^ r ≤ r * ((j : ℝ) + 1) ^ (r - 1) := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ -1 / ((j : ℝ) + 1) by
    rw [le_div_iff₀ hj1]; have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith) hr
  have e1 : 1 + -1 / ((j : ℝ) + 1) = (j : ℝ) / ((j : ℝ) + 1) := by field_simp; ring
  rw [e1, div_rpow (Nat.cast_nonneg j) hj1.le] at hb
  have hpos : 0 < ((j : ℝ) + 1) ^ r := rpow_pos_of_pos hj1 r
  have e2 : ((j : ℝ) + 1) ^ (r - 1) = ((j : ℝ) + 1) ^ r / ((j : ℝ) + 1) := by
    rw [rpow_sub_one hj1.ne']
  rw [e2]
  rw [le_div_iff₀ hpos] at hb
  have : r * (-1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) ^ r = -(r * (((j : ℝ) + 1) ^ r / ((j : ℝ) + 1))) := by
    field_simp
  nlinarith [this]

lemma real_tail (r m2 : ℝ) (hr : 2 ≤ r) (hm2 : 1 ≤ m2) :
    r * ((r - 1) / (exp 1 * (1 / (4 * m2) / 4))) ^ (r - 1) * exp (1 / (4 * m2) / 4) *
      (1 - exp (-(1 / (4 * m2) / 4)))⁻¹ ≤ 6 * (6 * m2 * r) ^ r := by
  have he : (27 : ℝ) / 10 ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have hm0 : 0 < m2 := by linarith
  have hr0 : 0 < r := by linarith
  set δ := 1 / (4 * m2) / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ' : δ = 1 / (16 * m2) := by rw [hδ]; field_simp; ring
  have h1 : (r - 1) / (exp 1 * δ) ≤ 6 * m2 * r := by
    rw [hδ', div_le_iff₀ (by positivity)]
    have : 6 * m2 * r * (exp 1 * (1 / (16 * m2))) = exp 1 * 6 * r / 16 := by
      field_simp
    rw [this]; nlinarith
  have h1' : ((r - 1) / (exp 1 * δ)) ^ (r - 1) ≤ (6 * m2 * r) ^ (r - 1) :=
    rpow_le_rpow (div_nonneg (by linarith) (by positivity)) h1 (by linarith)
  have h2 : exp δ ≤ 2 := by
    have hδh : δ ≤ 1 / 2 := by
      rw [hδ', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : exp δ ≤ exp (1 / 2) := exp_le_exp.mpr hδh
    have h22 : exp (1 / 2 : ℝ) ≤ 2 := by
      have := exp_one_lt_d9
      have h' : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    linarith
  have h3 : (1 - exp (-δ))⁻¹ ≤ 17 * m2 := by
    refine (geom_inv_le' δ hδ0).trans ?_
    rw [hδ', one_div_one_div]; linarith
  have hb : 0 ≤ 6 * m2 * r := by positivity
  have hsplit : (6 * m2 * r) ^ r = (6 * m2 * r) ^ (r - 1) * (6 * m2 * r) := by
    rw [← rpow_add_one (by positivity)]; ring_nf
  have hpos1 : 0 ≤ (6 * m2 * r) ^ (r - 1) := by positivity
  calc r * ((r - 1) / (exp 1 * δ)) ^ (r - 1) * exp δ * (1 - exp (-δ))⁻¹
      ≤ r * (6 * m2 * r) ^ (r - 1) * 2 * (17 * m2) := by
        have hlt : exp (-δ) < 1 := by
          have := exp_lt_exp.mpr (show -δ < 0 by linarith); rwa [exp_zero] at this
        have : 0 ≤ (1 - exp (-δ))⁻¹ := inv_nonneg.mpr (by linarith)
        gcongr
    _ ≤ 6 * (6 * m2 * r) ^ r := by rw [hsplit]; nlinarith


lemma real_tail2 (r t m2 : ℝ) (hr : 2 ≤ r) (ht : 1 ≤ t) (hm2 : 1 ≤ m2) :
    7 * (6 * m2 * r) ^ r ≤
      76 / 100 * (m2 + 1) ^ r * (240 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) * t ^ (r / 2) := by
  have hr0 : 0 ≤ r := by linarith
  have e1 : (6 * m2 * r) ^ r = 6 ^ r * m2 ^ r * r ^ r := by
    rw [mul_rpow (by positivity) hr0, mul_rpow (by norm_num) (by linarith)]
  have h1 : m2 ^ r ≤ (m2 + 1) ^ r := rpow_le_rpow (by linarith) (by linarith) hr0
  have h2 : r ^ r ≤ r ^ ((3 : ℝ) / 2 * r) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : (1 : ℝ) ≤ t ^ (r / 2) := one_le_rpow ht (by linarith)
  have h4 : 7 * (6 : ℝ) ^ r ≤ 76 / 100 * 240 ^ r := by
    have e : (240 : ℝ) ^ r = 6 ^ r * 40 ^ r := by
      rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h40 : (40 : ℝ) ^ (2 : ℝ) ≤ 40 ^ r := rpow_le_rpow_of_exponent_le (by norm_num) hr
    have : (40 : ℝ) ^ (2 : ℝ) = 1600 := by norm_num
    rw [e]; have h6 : 0 < (6 : ℝ) ^ r := by positivity
    nlinarith
  rw [e1]
  have hA : 0 ≤ (6 : ℝ) ^ r := by positivity
  have hB : 0 ≤ m2 ^ r := by positivity
  have hC : 0 ≤ r ^ r := by positivity
  calc 7 * (6 ^ r * m2 ^ r * r ^ r) = (7 * 6 ^ r) * m2 ^ r * r ^ r * 1 := by ring
    _ ≤ (76 / 100 * 240 ^ r) * (m2 + 1) ^ r * r ^ ((3 : ℝ) / 2 * r) * t ^ (r / 2) := by
        gcongr
    _ = _ := by ring

lemma real_main (r t m2 mr : ℝ) (hr : 2 ≤ r) (ht : 1 ≤ t) (hm2 : 1 ≤ m2) (hmr : 0 ≤ mr) :
    3 ^ (r - 1) * (1 + t * mr + 4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (5 * t) ^ (r / 2) * (mr + 1)) ≤
      21 / 100 * (m2 + 1) * (120 : ℝ) ^ r * r ^ r * (mr + 1) * t ^ (r / 2) := by
  have hr0 : 0 ≤ r := by linarith
  set T := t ^ (r / 2) with hT
  have hT1 : t ≤ T := by
    calc t = t ^ (1 : ℝ) := (rpow_one t).symm
      _ ≤ T := rpow_le_rpow_of_exponent_le ht (by linarith)
  have hT0 : 1 ≤ T := le_trans ht hT1
  have e1 : (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (5 * t) ^ (r / 2) =
      (86 / 10 * (5 : ℝ) ^ ((1 : ℝ) / 2)) ^ r * r ^ (r / 2) * T := by
    rw [hT, mul_rpow (by norm_num) (by positivity), mul_rpow (by norm_num) (by linarith),
      mul_rpow (by norm_num) (by positivity), ← rpow_mul hr0, ← rpow_mul (by norm_num)]
    ring_nf
  have h5 : (5 : ℝ) ^ ((1 : ℝ) / 2) ≤ 9 / 4 := by
    rw [← sqrt_eq_rpow, sqrt_le_left (by norm_num)]; norm_num
  have h86 : (86 / 10 * (5 : ℝ) ^ ((1 : ℝ) / 2)) ^ r ≤ (1935 / 100 : ℝ) ^ r :=
    rpow_le_rpow (by positivity) (by nlinarith) hr0
  set W := (1935 / 100 : ℝ) ^ r with hW
  have hW2 : 2 ≤ W := by
    have : (1935 / 100 : ℝ) ^ (1 : ℝ) ≤ W := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [rpow_one] at this; linarith
  have hrr : 1 ≤ r ^ (r / 2) := one_le_rpow (by linarith) (by linarith)
  have hrr2 : r ^ (r / 2) ≤ r ^ r := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hinside : 1 + t * mr + 4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (5 * t) ^ (r / 2) * (mr + 1) ≤
      5 * W * r ^ (r / 2) * (mr + 1) * T := by
    rw [mul_assoc 4, e1]
    have hP : 0 ≤ (86 / 10 * (5 : ℝ) ^ ((1 : ℝ) / 2)) ^ r := by positivity
    have q1 : 1 + t * mr ≤ 2 * (mr + 1) * T := by nlinarith
    have q2 : (86 / 10 * (5 : ℝ) ^ ((1 : ℝ) / 2)) ^ r * r ^ (r / 2) * T * (mr + 1) ≤
        W * r ^ (r / 2) * T * (mr + 1) := by gcongr
    have q3 : 2 * (mr + 1) * T ≤ W * r ^ (r / 2) * (mr + 1) * T := by
      have : 2 ≤ W * r ^ (r / 2) := by nlinarith
      have hm : 0 ≤ (mr + 1) * T := by positivity
      nlinarith
    nlinarith
  have h3 : (3 : ℝ) ^ (r - 1) * 3 = 3 ^ r := by rw [← rpow_add_one (by norm_num)]; ring_nf
  have h120 : 5 * (3 * 1935 / 100 : ℝ) ^ r ≤ 126 / 100 * 120 ^ r := by
    have e : (120 : ℝ) ^ r = (3 * 1935 / 100 : ℝ) ^ r * (12000 / 5805 : ℝ) ^ r := by
      rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hq : (12000 / 5805 : ℝ) ^ (2 : ℝ) ≤ (12000 / 5805 : ℝ) ^ r :=
      rpow_le_rpow_of_exponent_le (by norm_num) hr
    have : (12000 / 5805 : ℝ) ^ (2 : ℝ) = (12000 / 5805 : ℝ) ^ (2 : ℕ) := by norm_cast
    rw [e]; have hp : 0 < (3 * 1935 / 100 : ℝ) ^ r := by positivity
    nlinarith
  have e3W : (3 : ℝ) ^ r * W = (3 * 1935 / 100) ^ r := by
    rw [hW, ← mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h3p : 0 ≤ (3 : ℝ) ^ (r - 1) := by positivity
  calc 3 ^ (r - 1) * (1 + t * mr + 4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (5 * t) ^ (r / 2) * (mr + 1))
      ≤ 3 ^ (r - 1) * (5 * W * r ^ (r / 2) * (mr + 1) * T) := by gcongr
    _ = (5 * (3 ^ r * W)) / 3 * r ^ (r / 2) * (mr + 1) * T := by rw [← h3]; ring
    _ ≤ (126 / 100 * 120 ^ r) / 3 * r ^ r * (mr + 1) * T := by
        rw [e3W]; gcongr
    _ = 42 / 100 * 120 ^ r * r ^ r * (mr + 1) * T := by ring
    _ ≤ 21 / 100 * (m2 + 1) * (120 : ℝ) ^ r * r ^ r * (mr + 1) * T := by
        have : 0 ≤ (120 : ℝ) ^ r * r ^ r * (mr + 1) * T := by positivity
        nlinarith


lemma pow_le_exp (u lam r : ℝ) (hu : 0 ≤ u) (hl : 0 < lam) (hr : 0 < r) :
    u ^ r ≤ (r / (exp 1 * lam)) ^ r * exp (lam * u) := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ exp (v - 1) := fun v _ => by
    have := add_one_le_exp (v - 1); linarith
  have h1 : lam * u / r ≤ exp (lam * u / r - 1) := key _ (by positivity)
  have h2 : (lam * u / r) ^ r ≤ exp (lam * u / r - 1) ^ r :=
    rpow_le_rpow (by positivity) h1 hr.le
  rw [← exp_mul, sub_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h2
  rw [div_rpow (by positivity) hr.le, mul_rpow hl.le hu] at h2
  have e1 : exp (lam * u - r) = exp (lam * u) * exp (-r) := by rw [← exp_add]; ring_nf
  rw [e1] at h2
  have hlr : 0 < lam ^ r := rpow_pos_of_pos hl r
  have hrr : 0 < r ^ r := rpow_pos_of_pos hr r
  rw [div_rpow hr.le (by positivity), mul_rpow (exp_pos 1).le hl.le, exp_one_rpow]
  rw [div_le_iff₀ hrr] at h2
  have e2 : exp (-r) = (exp r)⁻¹ := exp_neg r
  rw [e2] at h2
  have : u ^ r = lam ^ r * u ^ r / lam ^ r := by field_simp
  rw [this, div_le_iff₀ hlr]
  have hexp : 0 < exp r := exp_pos r
  calc lam ^ r * u ^ r ≤ exp (lam * u) * (exp r)⁻¹ * r ^ r := h2
    _ = r ^ r / (exp r * lam ^ r) * exp (lam * u) * lam ^ r := by field_simp

lemma sq_le_rpow (x r : ℝ) (hx : 0 ≤ x) (hr : 2 ≤ r) : x ^ 2 ≤ 1 + x ^ r := by
  rcases le_or_gt x 1 with h | h
  · have : x ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ x ^ r := rpow_nonneg hx r
    linarith
  · have : x ^ (2:ℝ) ≤ x ^ r := rpow_le_rpow_of_exponent_le h.le hr
    rw [rpow_two] at this; linarith

lemma sub_one_rpow (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) : |x - 1| ^ r ≤ x ^ r + 1 := by
  rcases le_or_gt x 1 with h | h
  · have h1 : |x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have : |x - 1| ^ r ≤ 1 := rpow_le_one (abs_nonneg _) h1 hr
    linarith [rpow_nonneg hx r]
  · have h1 : |x - 1| ≤ x := by rw [abs_of_nonneg (by linarith)]; linarith
    have : |x - 1| ^ r ≤ x ^ r := rpow_le_rpow (abs_nonneg _) h1 hr
    linarith

lemma sq_fin (hS : IsTimeLaw μS) (r : ℝ) (hr : 2 ≤ r)
    (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤ := by
  have hle : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS ≤ ∫⁻ x, (1 + ENNReal.ofReal (x ^ r)) ∂μS := by
    apply lintegral_mono_ae
    filter_upwards [ae_nonneg hS] with x hx
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (rpow_nonneg hx r)]
    exact ENNReal.ofReal_le_ofReal (sq_le_rpow x r hx hr)
  rw [lintegral_add_left measurable_const] at hle
  simp only [lintegral_const, measure_univ, mul_one] at hle
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hSr⟩)

lemma pt_bound (R t : ℝ) (X : ℕ → ℝ) (hR : 0 < R) (hX : ∀ j, 0 ≤ X j)
    (hdiv : ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, X j) (ht : 1 ≤ t) (r : ℝ) (hr : 2 ≤ r)
    (K : ℕ) (hK : 4 * t ≤ K) :
    ENNReal.ofReal (|(eqCount R X t : ℝ) - t| ^ r) ≤
      ENNReal.ofReal (3 ^ (r - 1)) * (1 + ENNReal.ofReal (min R t ^ r) +
        ENNReal.ofReal (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun k => |∑ j ∈ Finset.range k, (X j - 1)|)) ^ r)) +
      ENNReal.ofReal ((K : ℝ) ^ r) * (if R + ∑ j ∈ Finset.range K, X j ≤ t then 1 else 0) +
      ∑ k ∈ Finset.range (eqCount R X t),
        ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) := by
  have hM0 : 0 ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
      (fun k => |∑ j ∈ Finset.range k, (X j - 1)|) :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun k => |∑ j ∈ Finset.range k, (X j - 1)|)
      (Finset.mem_range.mpr (Nat.succ_pos K)))
  have hc := count_lt_iff R X hR.le hX hdiv t K
  have hr0 : 0 < r := by linarith
  rcases le_or_gt (eqCount R X t) K with hNK | hNK
  · have hd := det_bound R t X hR hX hdiv (by linarith) K hNK
    have hmin : 0 ≤ min R t := le_min hR.le (by linarith)
    have h3 := pow3 1 (min R t) _ r zero_le_one hmin hM0 (by linarith)
    have hp : |(eqCount R X t : ℝ) - t| ^ r ≤ (1 + min R t + (Finset.range (K + 1)).sup'
        Finset.nonempty_range_add_one (fun k => |∑ j ∈ Finset.range k, (X j - 1)|)) ^ r :=
      rpow_le_rpow (abs_nonneg _) hd hr0.le
    rw [one_rpow] at h3
    have : ENNReal.ofReal (|(eqCount R X t : ℝ) - t| ^ r) ≤ ENNReal.ofReal (3 ^ (r - 1)) *
        (1 + ENNReal.ofReal (min R t ^ r) + ENNReal.ofReal (((Finset.range (K + 1)).sup'
          Finset.nonempty_range_add_one (fun k => |∑ j ∈ Finset.range k, (X j - 1)|)) ^ r)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (rpow_nonneg hmin r),
        ← ENNReal.ofReal_add (add_nonneg zero_le_one (rpow_nonneg hmin r)) (rpow_nonneg hM0 r),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hp.trans h3)
    exact this.trans (le_add_right (le_add_right le_rfl))
  · have hin : R + ∑ j ∈ Finset.range K, X j ≤ t := hc.mp hNK
    rw [if_pos hin, mul_one]
    have hKr : (K : ℝ) ≤ (eqCount R X t : ℝ) := by exact_mod_cast hNK.le
    have htN : t ≤ (eqCount R X t : ℝ) := by
      have : (0:ℝ) ≤ K := Nat.cast_nonneg K; linarith
    have hab : |(eqCount R X t : ℝ) - t| ≤ (eqCount R X t : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hp : |(eqCount R X t : ℝ) - t| ^ r ≤ (eqCount R X t : ℝ) ^ r :=
      rpow_le_rpow (abs_nonneg _) hab hr0.le
    have htel := tel r hr0 K (eqCount R X t) hNK.le
    have hnn : ∀ k ∈ Finset.range (eqCount R X t),
        0 ≤ (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) := by
      intro k _; split_ifs
      · exact sub_nonneg.mpr (rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hr0.le)
      · exact le_rfl
    have : ENNReal.ofReal (|(eqCount R X t : ℝ) - t| ^ r) ≤ ENNReal.ofReal ((K : ℝ) ^ r) +
        ∑ k ∈ Finset.range (eqCount R X t),
          ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) := by
      rw [← ENNReal.ofReal_sum_of_nonneg hnn,
        ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hnn), htel]
      apply ENNReal.ofReal_le_ofReal; linarith
    rw [add_assoc]; exact this.trans le_add_self

lemma comb (k a b c d : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal k * (1 + ENNReal.ofReal a + ENNReal.ofReal b) + ENNReal.ofReal c +
      ENNReal.ofReal d = ENNReal.ofReal (k * (1 + a + b) + c + d) := by
  have h1 : 0 ≤ k * (1 + a + b) := mul_nonneg hk (by linarith)
  rw [ENNReal.ofReal_add (by linarith) hd, ENNReal.ofReal_add h1 hc, ENNReal.ofReal_mul hk,
    ENNReal.ofReal_add (by linarith) hb, ENNReal.ofReal_add zero_le_one ha, ENNReal.ofReal_one]

section c13b
variable (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
  (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
include hS hY hind h0 h1

lemma tail_K (hS1 : mean μS = 1) (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) (t : ℝ) (j : ℕ)
    (hj : 4 * t ≤ j) :
    P {ω | Y none ω + ∑ i ∈ Finset.range j, Y (some i) ω ≤ t} ≤
      ENNReal.ofReal (exp (-(1 / (4 * ∫ x, x ^ 2 ∂μS) / 2 * j))) := by
  have hm1 : 1 ≤ ∫ x, x ^ 2 ∂μS := m2_ge_one hS hS1 hS2
  have hq := exp_moment hS hS1 hS2 (1 / (2 * ∫ x, x ^ 2 ∂μS)) (by positivity)
  set m2 := ∫ x, x ^ 2 ∂μS with hm2
  have hm0 : 0 < m2 := by linarith
  have e : 1 - 1 / (2 * m2) + (1 / (2 * m2)) ^ 2 * m2 = 1 - 1 / (4 * m2) := by
    field_simp; ring
  rw [e] at hq
  refine (tail_gen hS Y hY hind h0 h1 _ _ (by positivity) hq t j).trans ?_
  have hq0 : 0 ≤ 1 - 1 / (4 * m2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  rw [← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h1' : 1 - 1 / (4 * m2) ≤ exp (-(1 / (4 * m2))) := by
    have := add_one_le_exp (-(1 / (4 * m2))); linarith
  have h2 : (1 - 1 / (4 * m2)) ^ j ≤ exp (-(1 / (4 * m2))) ^ j := pow_le_pow_left₀ hq0 h1' j
  rw [← exp_nat_mul] at h2
  have hjt : 1 / (2 * m2) * t ≤ 1 / (8 * m2) * j := by
    have e1 : 1 / (2 * m2) * t = (4 * t) / (8 * m2) := by field_simp; ring
    have e2 : 1 / (8 * m2) * (j : ℝ) = j / (8 * m2) := by field_simp
    rw [e1, e2]; gcongr
  calc exp (1 / (2 * m2) * t) * (1 - 1 / (4 * m2)) ^ j
      ≤ exp (1 / (2 * m2) * t) * exp (j * -(1 / (4 * m2))) := by gcongr
    _ = exp (1 / (2 * m2) * t + j * -(1 / (4 * m2))) := by rw [exp_add]
    _ ≤ _ := by
        apply exp_le_exp.mpr
        have e2 : -(1 / (4 * m2) / 2 * (j:ℝ)) = 1 / (8 * m2) * j + j * -(1 / (4 * m2)) := by
          field_simp; ring
        rw [e2]; linarith

lemma K_part (hS1 : mean μS = 1) (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) (r : ℝ)
    (hr : 2 ≤ r) (t : ℝ) (K : ℕ) (hK : 4 * t ≤ K) :
    ENNReal.ofReal ((K:ℝ) ^ r) * P {ω | Y none ω + ∑ i ∈ Finset.range K, Y (some i) ω ≤ t} ≤
      ENNReal.ofReal ((6 * (∫ x, x ^ 2 ∂μS) * r) ^ r) := by
  have hT := tail_K hS Y hY hind h0 h1 hS1 hS2 t K hK
  have hm1 : 1 ≤ ∫ x, x ^ 2 ∂μS := m2_ge_one hS hS1 hS2
  set m2 := ∫ x, x ^ 2 ∂μS with hm2
  have hm0 : 0 < m2 := by linarith
  have hr0 : 0 < r := by linarith
  set lam := 1 / (4 * m2) / 2 with hlam
  have hl0 : 0 < lam := by positivity
  calc ENNReal.ofReal ((K:ℝ) ^ r) * P {ω | Y none ω + ∑ i ∈ Finset.range K, Y (some i) ω ≤ t}
      ≤ ENNReal.ofReal ((K:ℝ) ^ r) * ENNReal.ofReal (exp (-(lam * K))) := by gcongr
    _ = ENNReal.ofReal ((K:ℝ) ^ r * exp (-(lam * K))) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hp := pow_le_exp (K:ℝ) lam r (Nat.cast_nonneg K) hl0 hr0
        have he : exp (lam * K) * exp (-(lam * K)) = 1 := by rw [← exp_add]; simp
        have h8 : r / (exp 1 * lam) ≤ 6 * m2 * r := by
          have he1 : (27:ℝ) / 10 ≤ exp 1 := by have := exp_one_gt_d9; linarith
          rw [div_le_iff₀ (by positivity), hlam]
          have : 6 * m2 * r * (exp 1 * (1 / (4 * m2) / 2)) = 6 * r * exp 1 / 8 := by
            field_simp; ring
          rw [this]; nlinarith
        have hb : 0 ≤ r / (exp 1 * lam) := div_nonneg hr0.le (by positivity)
        calc (K:ℝ) ^ r * exp (-(lam * K))
            ≤ (r / (exp 1 * lam)) ^ r * exp (lam * K) * exp (-(lam * K)) := by gcongr
          _ = (r / (exp 1 * lam)) ^ r := by rw [mul_assoc, he, mul_one]
          _ ≤ (6 * m2 * r) ^ r := rpow_le_rpow hb h8 hr0.le

lemma sum_part (hS1 : mean μS = 1) (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) (r : ℝ)
    (hr : 2 ≤ r) (t : ℝ) (K : ℕ) (hK : 4 * t ≤ K) :
    ∫⁻ ω, ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t),
        ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) ∂P ≤
      ENNReal.ofReal (6 * (6 * (∫ x, x ^ 2 ∂μS) * r) ^ r) := by
  rw [layer hS Y hY hind h0 h1 t]
  have hm1 : 1 ≤ ∫ x, x ^ 2 ∂μS := m2_ge_one hS hS1 hS2
  have hT := fun (k : ℕ) (hk : 4 * t ≤ (k : ℝ)) => tail_K hS Y hY hind h0 h1 hS1 hS2 t k hk
  set m2 := ∫ x, x ^ 2 ∂μS with hm2
  have hm0 : 0 < m2 := by linarith
  have hr0 : 0 < r := by linarith
  set δ := 1 / (4 * m2) / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hC0 : 0 ≤ (r - 1) / (exp 1 * δ) := div_nonneg (by linarith) (by positivity)
  set A := r * ((r - 1) / (exp 1 * δ)) ^ (r - 1) * exp δ with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hr0.le (rpow_nonneg hC0 _)) (exp_pos _).le
  have hterm : ∀ k : ℕ, ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) *
      P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} ≤
      ENNReal.ofReal (A * exp (-δ) ^ k) := by
    intro k
    split_ifs with hk
    · have hTk := hT k (by have : (K:ℝ) ≤ k := by exact_mod_cast hk
                           linarith)
      have hΔ : 0 ≤ ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r :=
        sub_nonneg.mpr (rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hr0.le)
      calc _ ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ r - (k : ℝ) ^ r) *
            ENNReal.ofReal (exp (-(1 / (4 * m2) / 2 * k))) := by gcongr
        _ = ENNReal.ofReal ((((k : ℝ) + 1) ^ r - (k : ℝ) ^ r) *
            exp (-(1 / (4 * m2) / 2 * k))) := (ENNReal.ofReal_mul hΔ).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have hb := bern r (by linarith) k
            have hp := pow_le_exp ((k:ℝ) + 1) δ (r - 1) (by positivity) hδ0 (by linarith)
            have e1 : exp (-(1 / (4 * m2) / 2 * k)) = exp (-δ * k) * exp (-δ * k) := by
              rw [← exp_add]; congr 1; rw [hδ]; ring
            have e2 : exp (δ * ((k:ℝ) + 1)) * exp (-δ * k) = exp δ := by
              rw [← exp_add]; congr 1; ring
            have e3 : exp (-δ) ^ k = exp (-δ * k) := by rw [← exp_nat_mul]; ring_nf
            rw [e3, e1]
            have hE : 0 ≤ exp (-δ * k) := (exp_pos _).le
            calc (((k:ℝ) + 1) ^ r - (k:ℝ) ^ r) * (exp (-δ * k) * exp (-δ * k))
                ≤ (r * (((r - 1) / (exp 1 * δ)) ^ (r - 1) * exp (δ * ((k:ℝ) + 1)))) *
                    (exp (-δ * k) * exp (-δ * k)) :=
                  mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hp hr0.le))
                    (by positivity)
              _ = r * ((r - 1) / (exp 1 * δ)) ^ (r - 1) *
                    (exp (δ * ((k:ℝ) + 1)) * exp (-δ * k)) * exp (-δ * k) := by ring
              _ = A * exp (-δ * k) := by rw [e2, hA]
    · simp
  have hlt : exp (-δ) < 1 := by
    have := exp_lt_exp.mpr (show -δ < 0 by linarith); rwa [exp_zero] at this
  calc ∑' k, ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) *
        P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t}
      ≤ ∑' k : ℕ, ENNReal.ofReal (A * exp (-δ) ^ k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, A * exp (-δ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one (exp_pos _).le hlt).mul_left A)).symm
    _ = ENNReal.ofReal (A * (1 - exp (-δ))⁻¹) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hlt]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal; rw [hA]; exact real_tail r m2 hr hm1

lemma min_part (hS1 : mean μS = 1) (r : ℝ) (hr : 2 ≤ r)
    (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (min (Y none ω) t ^ r) ∂P ≤ ENNReal.ofReal (t * ∫ x, x ^ r ∂μS) := by
  have hrate : rate μS = 1 := by unfold rate; rw [hS1]; norm_num
  have hg := good_single hS Y hY hind h0 h1
  calc ∫⁻ ω, ENNReal.ofReal (min (Y none ω) t ^ r) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal t * ENNReal.ofReal (Y none ω ^ (r - 1)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hg] with ω hω
        rw [← ENNReal.ofReal_mul ht]
        apply ENNReal.ofReal_le_ofReal
        have hm0 : 0 ≤ min (Y none ω) t := le_min hω.1.le ht
        have hmR : min (Y none ω) t ≤ Y none ω := min_le_left _ _
        have hmt : min (Y none ω) t ≤ t := min_le_right _ _
        have e : min (Y none ω) t ^ r = min (Y none ω) t ^ (r - 1) * min (Y none ω) t := by
          have := rpow_add' hm0 (show r - 1 + 1 ≠ 0 by linarith)
          rw [sub_add_cancel, rpow_one] at this; exact this
        rw [e]
        calc min (Y none ω) t ^ (r - 1) * min (Y none ω) t ≤ Y none ω ^ (r - 1) * t :=
              mul_le_mul (rpow_le_rpow hm0 hmR (by linarith)) hmt hm0
                (rpow_nonneg hω.1.le _)
          _ = t * Y none ω ^ (r - 1) := by ring
    _ = ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal (z ^ (r - 1)) ∂(eqLaw μS) := by
        rw [lintegral_const_mul _ (show Measurable fun ω => ENNReal.ofReal (Y none ω ^ (r - 1)) from
            ENNReal.measurable_ofReal.comp ((hY none).pow_const _)),
          ← h0, lintegral_map (by fun_prop) (hY none)]
    _ ≤ ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS := by
        exact mul_le_mul_of_nonneg_left (eqLaw_moment hS hrate r (by linarith)) (by positivity)
    _ = _ := by rw [(lintegral_rpow_eq hS r hSr).2, ← ENNReal.ofReal_mul ht]

lemma max_part (hS1 : mean μS = 1) (r : ℝ) (hr : 2 ≤ r)
    (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤) (K : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ j ∈ Finset.range k, (Y (some j) ω - 1)|)) ^ r) ∂P ≤
      ENNReal.ofReal (4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (K : ℝ) ^ (r / 2)) *
        ENNReal.ofReal (∫ x, x ^ r ∂μS + 1) := by
  have hSi : ∀ i, Integrable (Y (some i)) P := fun i => by
    have : Integrable (fun x : ℝ => x) (P.map (Y (some i))) := by rw [h1 i]; exact hS.integrable
    exact (integrable_map_measure this.aestronglyMeasurable (hY _).aemeasurable).mp this
  have hmean : ∀ i, ∫ ω, Y (some i) ω ∂P = 1 := fun i => by
    have := integral_map (μ := P) (hY (some i)).aemeasurable (f := fun x : ℝ => x)
      measurable_id'.aestronglyMeasurable
    rw [h1 i] at this
    unfold mean at hS1
    rw [← this]; exact hS1
  have hmr0 : 0 ≤ ∫ x, x ^ r ∂μS :=
    integral_nonneg_of_ae (Filter.Eventually.mono (ae_nonneg hS) fun x hx => rpow_nonneg hx r)
  have hX0 : ∫⁻ ω, ENNReal.ofReal (|Y (some 0) ω - 1| ^ r) ∂P ≤
      ENNReal.ofReal (∫ x, x ^ r ∂μS + 1) := by
    rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (|x - 1| ^ r)) (by fun_prop) (hY _), h1 0]
    calc ∫⁻ x, ENNReal.ofReal (|x - 1| ^ r) ∂μS ≤ ∫⁻ x, (ENNReal.ofReal (x ^ r) + 1) ∂μS := by
          apply lintegral_mono_ae
          filter_upwards [ae_nonneg hS] with x hx
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (rpow_nonneg hx r) zero_le_one]
          exact ENNReal.ofReal_le_ofReal (sub_one_rpow x r hx (by linarith))
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, (lintegral_rpow_eq hS r hSr).2]
          simp only [lintegral_const, measure_univ, mul_one]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hmr0 zero_le_one]
  have hind' : iIndepFun (fun j ω => Y (some j) ω - 1) P := by
    have h' : iIndepFun (fun j : ℕ => Y (some j)) P :=
      hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
    exact h'.comp (fun _ x => x - 1) (fun _ => by fun_prop)
  have hm := maximal_mz P (fun j ω => Y (some j) ω - 1) (fun i => (hY _).sub_const 1) hind'
    (fun i => by
      show P.map ((fun x : ℝ => x - 1) ∘ Y (some i)) = P.map ((fun x : ℝ => x - 1) ∘ Y (some 0))
      rw [← Measure.map_map (by fun_prop) (hY _), ← Measure.map_map (by fun_prop) (hY _),
        h1 i, h1 0])
    (fun i => (hSi i).sub (integrable_const 1))
    (fun i => by
      show ∫ ω, (Y (some i) ω - 1) ∂P = 0
      rw [integral_sub (hSi i) (integrable_const 1), hmean i]; simp)
    r hr (lt_of_le_of_lt hX0 ENNReal.ofReal_lt_top) K
  refine hm.trans ?_
  gcongr


theorem c13 (hS1 : mean μS = 1) (r : ℝ) (hr : 2 ≤ r)
    (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤) (t : ℝ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (|(eqCount (Y none ω) (fun j => Y (some j) ω) t : ℝ) - t| ^ r) ∂P ≤
      ENNReal.ofReal ((76 / 100 * (∫ x, x ^ 2 ∂μS + 1) ^ r * (240 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) +
        21 / 100 * (∫ x, x ^ 2 ∂μS + 1) * (120 : ℝ) ^ r * r ^ r * (∫ x, x ^ r ∂μS + 1)) *
          t ^ (r / 2)) := by
  have hS2 := sq_fin hS r hr hSr
  have hm1 : 1 ≤ ∫ x, x ^ 2 ∂μS := m2_ge_one hS hS1 hS2
  have hmr0 : 0 ≤ ∫ x, x ^ r ∂μS :=
    integral_nonneg_of_ae (Filter.Eventually.mono (ae_nonneg hS) fun x hx => rpow_nonneg hx r)
  have hr0 : 0 < r := by linarith
  have hK : 4 * t ≤ (⌈4 * t⌉₊ : ℝ) := Nat.le_ceil _
  have hK5 : (⌈4 * t⌉₊ : ℝ) ≤ 5 * t := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * t by linarith); linarith
  have hKpart := K_part hS Y hY hind h0 h1 hS1 hS2 r hr t _ hK
  have hSpart := sum_part hS Y hY hind h0 h1 hS1 hS2 r hr t _ hK
  have hMpart := max_part hS Y hY hind h0 h1 hS1 r hr hSr ⌈4 * t⌉₊
  have hmin := min_part hS Y hY hind h0 h1 hS1 r hr hSr t (by linarith)
  set K := ⌈4 * t⌉₊ with hKdef
  have hg := good_single hS Y hY hind h0 h1
  have hT : ∀ k, Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY (some j))
  set M : Ω → ℝ := fun ω => (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |∑ j ∈ Finset.range k, (Y (some j) ω - 1)|) with hMdef
  have hMm : Measurable M := Finset.measurable_range_sup'' fun k _ =>
    (Finset.measurable_sum _ fun j _ => (hY _).sub_const 1).abs
  have ha : Measurable (fun ω => ENNReal.ofReal (min (Y none ω) t ^ r)) :=
    ENNReal.measurable_ofReal.comp (((hY none).min measurable_const).pow_const r)
  have hb : Measurable (fun ω => ENNReal.ofReal (M ω ^ r)) :=
    ENNReal.measurable_ofReal.comp (hMm.pow_const r)
  have hA : Measurable (fun ω => ENNReal.ofReal (3 ^ (r - 1)) *
      (1 + ENNReal.ofReal (min (Y none ω) t ^ r) + ENNReal.ofReal (M ω ^ r))) :=
    ((measurable_const.add ha).add hb).const_mul _
  have hite : Measurable (fun ω => if Y none ω + ∑ j ∈ Finset.range K, Y (some j) ω ≤ t
      then (1 : ENNReal) else 0) :=
    Measurable.ite (measurableSet_le (hT K) measurable_const) measurable_const measurable_const
  have hB : Measurable (fun ω => ENNReal.ofReal ((K:ℝ) ^ r) *
      (if Y none ω + ∑ j ∈ Finset.range K, Y (some j) ω ≤ t then (1 : ENNReal) else 0)) :=
    hite.const_mul _
  set m2 := ∫ x, x ^ 2 ∂μS with hm2
  set mr := ∫ x, x ^ r ∂μS with hmr
  calc ∫⁻ ω, ENNReal.ofReal (|(eqCount (Y none ω) (fun j => Y (some j) ω) t : ℝ) - t| ^ r) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (3 ^ (r - 1)) * (1 + ENNReal.ofReal (min (Y none ω) t ^ r) +
            ENNReal.ofReal (M ω ^ r)) +
          ENNReal.ofReal ((K:ℝ) ^ r) * (if Y none ω + ∑ j ∈ Finset.range K, Y (some j) ω ≤ t
            then (1 : ENNReal) else 0) +
          ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t),
            ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hg] with ω hω
        exact pt_bound (Y none ω) t (fun j => Y (some j) ω) hω.1 hω.2.1 hω.2.2 ht r hr K hK
    _ = ENNReal.ofReal (3 ^ (r - 1)) * (1 + ∫⁻ ω, ENNReal.ofReal (min (Y none ω) t ^ r) ∂P +
            ∫⁻ ω, ENNReal.ofReal (M ω ^ r) ∂P) +
          ENNReal.ofReal ((K:ℝ) ^ r) * P {ω | Y none ω + ∑ j ∈ Finset.range K, Y (some j) ω ≤ t} +
          ∫⁻ ω, ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t),
            ENNReal.ofReal (if K ≤ k then ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r else 0) ∂P := by
        have hAB : Measurable (fun ω => ENNReal.ofReal (3 ^ (r - 1)) *
            (1 + ENNReal.ofReal (min (Y none ω) t ^ r) + ENNReal.ofReal (M ω ^ r)) +
            ENNReal.ofReal ((K:ℝ) ^ r) * (if Y none ω + ∑ j ∈ Finset.range K, Y (some j) ω ≤ t
              then (1 : ENNReal) else 0)) := hA.add hB
        rw [lintegral_add_left hAB, lintegral_add_left hA]
        congr 1; congr 1
        · have hf1 : Measurable (fun ω => 1 + ENNReal.ofReal (min (Y none ω) t ^ r) +
              ENNReal.ofReal (M ω ^ r)) := (measurable_const.add ha).add hb
          have hf2 : Measurable (fun ω => 1 + ENNReal.ofReal (min (Y none ω) t ^ r)) :=
            measurable_const.add ha
          rw [lintegral_const_mul _ hf1, lintegral_add_left hf2, lintegral_add_left measurable_const]
          simp only [lintegral_const, measure_univ, mul_one]
        · rw [lintegral_const_mul _ hite]
          congr 1
          rw [← lintegral_indicator_one (measurableSet_le (hT K) measurable_const)]
          congr 1
    _ ≤ ENNReal.ofReal (3 ^ (r - 1)) * (1 + ENNReal.ofReal (t * mr) +
            ENNReal.ofReal (4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (5 * t) ^ (r / 2) * (mr + 1))) +
          ENNReal.ofReal ((6 * m2 * r) ^ r) + ENNReal.ofReal (6 * (6 * m2 * r) ^ r) := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl hmin) ?_) (by positivity)) hKpart) hSpart
        refine hMpart.trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
    _ = ENNReal.ofReal (3 ^ (r - 1) * (1 + t * mr +
            4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (5 * t) ^ (r / 2) * (mr + 1)) +
          (6 * m2 * r) ^ r + 6 * (6 * m2 * r) ^ r) :=
        comb _ _ _ _ _ (by positivity) (by nlinarith) (by positivity) (by positivity) (by positivity)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 := real_main r t m2 mr hr ht hm1 hmr0
        have h2 := real_tail2 r t m2 hr ht hm1
        rw [add_mul]; linarith

end c13b

end C13Aux
end GIGnBounds.Tail

open GIGnBounds.Tail GIGnBounds.Tail.C13Aux in
theorem solution (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (hS1 : mean μS = 1) (r : ℝ) (hr : 2 ≤ r) (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o)) (hind : iIndepFun Y P)
    (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (t : ℝ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (|(eqCount (Y none ω) (fun j => Y (some j) ω) t : ℝ) - t| ^ r) ∂P ≤
      ENNReal.ofReal ((76 / 100 * (∫ x, x ^ 2 ∂μS + 1) ^ r * (240 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) +
        21 / 100 * (∫ x, x ^ 2 ∂μS + 1) * (120 : ℝ) ^ r * r ^ r * (∫ x, x ^ r ∂μS + 1)) *
          t ^ (r / 2)) :=
  c13 hS Y hY hind h0 h1 hS1 r hr hSr t ht
