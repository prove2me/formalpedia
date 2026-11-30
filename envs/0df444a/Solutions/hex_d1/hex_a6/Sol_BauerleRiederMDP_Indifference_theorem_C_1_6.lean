-- Prove2me | solution 1 for BauerleRiederMDP.Indifference.theorem_C_1_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:12:38.002055+00:00
-- url     : https://prove2.me/submissions/1102b8e0-73d6-491c-ab3c-21f66889faf2

import Mathlib
import Definitions.hex_e7.hex_19.Def_BauerleRiederMDP_Indifference_FinancialMarket_NoArbitrage
import Definitions.hex_f2.hex_80.Def_BauerleRiederMDP_Indifference_FinancialMarket_IsEMM
import Definitions.hex_99.hex_df.Def_BauerleRiederMDP_Indifference_FinancialMarket_IsHedging

open MeasureTheory

namespace C16Aux

/-- integral of bounded G-measurable times a mean-zero increment vanishes -/
lemma integral_mul_eq_zero {Ω : Type*} {G : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hG : G ≤ m0) (Q : Measure Ω) [IsProbabilityMeasure Q] (f Z : Ω → ℝ)
    (hf : Measurable[G] f) (C : ℝ) (hfC : ∀ ω, |f ω| ≤ C) (hZ : Integrable Z Q)
    (hZ0 : Q[Z | G] =ᵐ[Q] 0) : ∫ ω, f ω * Z ω ∂Q = 0 := by
  have hfm : StronglyMeasurable[G] f := hf.stronglyMeasurable
  have hfg : Integrable (f * Z) Q := by
    refine hZ.bdd_mul (c := C) ((hfm.mono hG).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hfC ω
  have h1 := condExp_mul_of_stronglyMeasurable_left hfm hfg hZ
  have h2 : ∫ ω, (Q[f * Z | G]) ω ∂Q = ∫ ω, (f * Z) ω ∂Q := integral_condExp hG
  have h3 : ∫ ω, (Q[f * Z | G]) ω ∂Q = 0 := by
    have h4 : f * Q[Z | G] =ᵐ[Q] (0 : Ω → ℝ) := by
      filter_upwards [hZ0] with ω hω
      simp [Pi.mul_apply, hω]
    rw [integral_congr_ae (h1.trans h4)]
    simp
  simpa [Pi.mul_apply, h3] using h2.symm

lemma key {Ω : Type*} {G : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (hG : G ≤ m0)
    (Q : Measure Ω) [IsProbabilityMeasure Q] {d : ℕ} (Y : Ω → ℝ) (hY : Measurable[G] Y)
    (η : Fin d → Ω → ℝ) (hη : ∀ k, Measurable[G] (η k)) (Z : Fin d → Ω → ℝ)
    (hZ : ∀ k, Integrable (Z k) Q) (hZ0 : ∀ k, Q[Z k | G] =ᵐ[Q] 0) (W : Ω → ℝ)
    (hW : W =ᵐ[Q] fun ω => Y ω + ∑ k, η k ω * Z k ω) (hW0 : 0 ≤ᵐ[Q] W) :
    0 ≤ᵐ[Q] Y ∧ ∫⁻ ω, ENNReal.ofReal (W ω) ∂Q = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂Q := by
  -- localizing sets
  set A : ℕ → Set Ω := fun c => {ω | |Y ω| ≤ c ∧ ∀ k, |η k ω| ≤ c} with hA
  have hAm : ∀ c, MeasurableSet[G] (A c) := by
    intro c
    have : A c = {ω | |Y ω| ≤ c} ∩ ⋂ k, {ω | |η k ω| ≤ c} := by
      ext ω; simp [A]
    rw [this]
    have h1 : MeasurableSet[G] {ω | |Y ω| ≤ c} := (measurable_abs.comp hY) measurableSet_Iic
    have h2 : ∀ k, MeasurableSet[G] {ω | |η k ω| ≤ c} := fun k => (measurable_abs.comp (hη k)) measurableSet_Iic
    exact h1.inter (MeasurableSet.iInter h2)
  have hAmono : Monotone A := by
    intro a b hab ω hω
    exact ⟨hω.1.trans (by exact_mod_cast hab), fun k => (hω.2 k).trans (by exact_mod_cast hab)⟩
  have hAU : (⋃ c, A c) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨c, hc⟩ := exists_nat_ge (|Y ω| + ∑ k, |η k ω|)
    refine ⟨c, ?_, fun k => ?_⟩
    · have : 0 ≤ ∑ k, |η k ω| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · have : |η k ω| ≤ ∑ k, |η k ω| :=
        Finset.single_le_sum (f := fun k => |η k ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      linarith [abs_nonneg (Y ω)]
  -- the basic identity on B ∩ A c
  have hbase : ∀ (B : Set Ω), MeasurableSet[G] B → ∀ c : ℕ,
      Integrable ((B ∩ A c).indicator W) Q ∧ Integrable ((B ∩ A c).indicator Y) Q ∧
      ∫ ω, (B ∩ A c).indicator W ω ∂Q = ∫ ω, (B ∩ A c).indicator Y ω ∂Q := by
    intro B hB c
    have hS : MeasurableSet[G] (B ∩ A c) := hB.inter (hAm c)
    have hYi : Integrable ((B ∩ A c).indicator Y) Q := by
      refine Integrable.of_bound (C := c) ((hY.indicator hS).mono hG le_rfl).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω => by
        by_cases h : ω ∈ B ∩ A c
        · simpa [Set.indicator_of_mem h, Real.norm_eq_abs] using h.2.1
        · simp [Set.indicator_of_notMem h]
    have hfb : ∀ k ω, |(B ∩ A c).indicator (η k) ω| ≤ c := by
      intro k ω
      by_cases h : ω ∈ B ∩ A c
      · simpa [Set.indicator_of_mem h] using h.2.2 k
      · simp [Set.indicator_of_notMem h]
    have hfm : ∀ k, Measurable[G] ((B ∩ A c).indicator (η k)) := fun k => (hη k).indicator hS
    have hTi : ∀ k, Integrable (fun ω => (B ∩ A c).indicator (η k) ω * Z k ω) Q := by
      intro k
      refine (hZ k).bdd_mul (c := c) (((hfm k).stronglyMeasurable.mono hG).aestronglyMeasurable) ?_
      exact Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hfb k ω
    have heq : (B ∩ A c).indicator W =ᵐ[Q] fun ω => (B ∩ A c).indicator Y ω +
        ∑ k, (B ∩ A c).indicator (η k) ω * Z k ω := by
      filter_upwards [hW] with ω hω
      by_cases h : ω ∈ B ∩ A c
      · simp [Set.indicator_of_mem h, hω]
      · simp [Set.indicator_of_notMem h]
    have hRi : Integrable (fun ω => (B ∩ A c).indicator Y ω +
        ∑ k, (B ∩ A c).indicator (η k) ω * Z k ω) Q :=
      hYi.add (integrable_finsetSum _ fun k _ => hTi k)
    refine ⟨hRi.congr heq.symm, hYi, ?_⟩
    rw [integral_congr_ae heq, integral_add hYi (integrable_finsetSum _ fun k _ => hTi k),
      integral_finsetSum _ fun k _ => hTi k]
    have : ∀ k, ∫ ω, (B ∩ A c).indicator (η k) ω * Z k ω ∂Q = 0 := fun k =>
      integral_mul_eq_zero hG Q _ _ (hfm k) c (hfb k) (hZ k) (hZ0 k)
    simp [this]
  -- nonnegativity of Y
  have hYnn : 0 ≤ᵐ[Q] Y := by
    set B : Set Ω := {ω | Y ω < 0}
    have hB : MeasurableSet[G] B := hY measurableSet_Iio
    have hnull : ∀ c, Q (B ∩ A c) = 0 := by
      intro c
      obtain ⟨hWi, hYi, hI⟩ := hbase B hB c
      have hWnn : 0 ≤ ∫ ω, (B ∩ A c).indicator W ω ∂Q := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hW0] with ω hω
        by_cases h : ω ∈ B ∩ A c
        · simpa [Set.indicator_of_mem h] using hω
        · simp [Set.indicator_of_notMem h]
      have hneg : ∀ ω, 0 ≤ -(B ∩ A c).indicator Y ω := by
        intro ω
        by_cases h : ω ∈ B ∩ A c
        · simp only [Set.indicator_of_mem h]; exact neg_nonneg.2 (le_of_lt h.1)
        · simp [Set.indicator_of_notMem h]
      have hz : ∫ ω, -(B ∩ A c).indicator Y ω ∂Q = 0 := by
        have h1 : 0 ≤ ∫ ω, -(B ∩ A c).indicator Y ω ∂Q := integral_nonneg hneg
        rw [integral_neg] at h1 ⊢
        linarith
      have hae := (integral_eq_zero_iff_of_nonneg hneg hYi.neg).1 hz
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω h
      have : (B ∩ A c).indicator Y ω = Y ω := Set.indicator_of_mem h _
      simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hω
      have := h.1
      simp only [B, Set.mem_setOf_eq] at this
      linarith
    have : Q B = 0 := by
      have hBU : B = ⋃ c, B ∩ A c := by rw [← Set.inter_iUnion, hAU, Set.inter_univ]
      rw [hBU]; exact measure_iUnion_null hnull
    rw [Filter.EventuallyLE, ae_iff]
    simpa [B, not_le] using this
  refine ⟨hYnn, ?_⟩
  -- lintegral identity by monotone exhaustion
  have hdir : Directed (· ⊆ ·) A := hAmono.directed_le
  have hfull : ∀ f : Ω → ENNReal, ∫⁻ ω, f ω ∂Q = ⨆ c, ∫⁻ ω in A c, f ω ∂Q := by
    intro f
    rw [← setLIntegral_iUnion_of_directed f hdir, hAU, Measure.restrict_univ]
  rw [hfull, hfull]
  congr 1; funext c
  obtain ⟨hWi, hYi, hI⟩ := hbase Set.univ MeasurableSet.univ c
  simp only [Set.univ_inter] at hWi hYi hI
  have hAc : MeasurableSet (A c) := hG _ (hAm c)
  rw [integral_indicator hAc, integral_indicator hAc] at hI
  rw [integrable_indicator_iff hAc] at hWi hYi
  rw [← ofReal_integral_eq_lintegral_ofReal hWi (ae_restrict_of_ae hW0),
    ← ofReal_integral_eq_lintegral_ofReal hYi (ae_restrict_of_ae hYnn), hI]

end C16Aux

open MeasureTheory BauerleRiederMDP.Indifference BauerleRiederMDP.Indifference.FinancialMarket

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} (M : FinancialMarket Ω d N)
    (hNA : M.NoArbitrage) {Q : Measure Ω} (hQ : M.IsEMM Q) {H : Ω → ℝ}
    (hH : M.IsContingentClaim H) (φ : M.Strategy) (hφ : FinancialMarket.IsHedging φ H) :
    Integrable (fun ω => H ω / M.S0 N) Q ∧
      ∀ ω, FinancialMarket.X φ 0 ω = ∫ ω', H ω' / M.S0 N ∂Q := by
  obtain ⟨hQprob, hQP, hPQ, hmart⟩ := hQ
  have := hQprob
  have := M.isProb
  have hS0succ : ∀ n, M.S0 (n + 1) = M.S0 n * (1 + M.i (n + 1)) := fun n => by
    simp [FinancialMarket.S0, Finset.prod_range_succ]
  have hS0pos : ∀ n, n ≤ N → 0 < M.S0 n := by
    intro n hn
    unfold FinancialMarket.S0
    refine Finset.prod_pos fun t ht => ?_
    have := M.i_nonneg (t + 1) (by omega) (by simp at ht; omega)
    linarith
  have hSpos : ∀ n, n ≤ N → ∀ k, ∀ᵐ ω ∂Q, 0 < M.S n ω k := by
    intro n
    induction n with
    | zero =>
      intro _ k
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [M.S_zero]; exact M.s₀_pos k
    | succ n ih =>
      intro hn k
      filter_upwards [ih (by omega) k, hQP.ae_le (M.Rt_pos (n + 1) (by omega) hn k)] with ω h1 h2
      rw [M.S_succ n (by omega)]
      exact mul_pos h1 h2
  -- one step of the backward induction
  have hstep : ∀ n, n < N → 0 ≤ᵐ[Q] (fun ω => X φ (n + 1) ω / M.S0 (n + 1)) →
      0 ≤ᵐ[Q] (fun ω => Xplus φ n ω / M.S0 n) ∧
      ∫⁻ ω, ENNReal.ofReal (X φ (n + 1) ω / M.S0 (n + 1)) ∂Q =
        ∫⁻ ω, ENNReal.ofReal (Xplus φ n ω / M.S0 n) ∂Q := by
    intro n hn hW0
    have hSn : ∀ k, Measurable[M.F n] fun ω => M.S n ω k / M.S0 n := fun k =>
      (M.S_adapted n hn.le k).div_const _
    have hY : Measurable[M.F n] fun ω => Xplus φ n ω / M.S0 n := by
      unfold Xplus
      exact ((φ.adapted0 n hn).add (Finset.measurable_sum _ fun k _ => φ.adapted n hn k)).div_const _
    have hη : ∀ k, Measurable[M.F n] fun ω => φ.φ n ω k / M.S n ω k := fun k =>
      (φ.adapted n hn k).div (M.S_adapted n hn.le k)
    have hZ : ∀ k, Integrable (fun ω => M.S (n + 1) ω k / M.S0 (n + 1) - M.S n ω k / M.S0 n) Q :=
      fun k => ((hmart k).1 (n + 1) hn).sub ((hmart k).1 n hn.le)
    have hZ0 : ∀ k, Q[fun ω => M.S (n + 1) ω k / M.S0 (n + 1) - M.S n ω k / M.S0 n | M.F n]
        =ᵐ[Q] 0 := by
      intro k
      have h1 := condExp_sub ((hmart k).1 (n + 1) hn) ((hmart k).1 n hn.le) (M.F n) (μ := Q)
      have h2 := (hmart k).2 n hn
      have h3 : Q[fun ω => M.S n ω k / M.S0 n | M.F n] = fun ω => M.S n ω k / M.S0 n :=
        condExp_of_stronglyMeasurable (M.F.le n) (hSn k).stronglyMeasurable ((hmart k).1 n hn.le)
      have hfun : (fun ω => M.S (n + 1) ω k / M.S0 (n + 1) - M.S n ω k / M.S0 n) =
          (fun ω => M.S (n + 1) ω k / M.S0 (n + 1)) - (fun ω => M.S n ω k / M.S0 n) := rfl
      rw [hfun]
      filter_upwards [h1, h2] with ω e1 e2
      rw [e1, Pi.sub_apply, e2, h3]
      simp
    refine C16Aux.key (M.F.le n) Q _ hY _ hη _ hZ hZ0 _ ?_ hW0
    filter_upwards [ae_all_iff.2 fun k => hSpos n hn.le k] with ω hpos
    have hS0 := hS0pos n hn.le
    have hi : 0 < 1 + M.i (n + 1) := by have := M.i_nonneg (n + 1) (by omega) hn; linarith
    have hterm : ∀ k, φ.φ n ω k / M.S n ω k *
        (M.S (n + 1) ω k / M.S0 (n + 1) - M.S n ω k / M.S0 n) =
        φ.φ n ω k * M.Rt (n + 1) ω k / M.S0 (n + 1) - φ.φ n ω k / M.S0 n := by
      intro k
      rw [M.S_succ n hn ω k]
      have := (hpos k).ne'
      field_simp
    show X φ (n + 1) ω / M.S0 (n + 1) = Xplus φ n ω / M.S0 n + ∑ k, φ.φ n ω k / M.S n ω k *
        (M.S (n + 1) ω k / M.S0 (n + 1) - M.S n ω k / M.S0 n)
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_div]
    simp only [X, Xplus]
    rw [hS0succ]
    field_simp
    ring
  -- backward induction
  have hind : ∀ j, j ≤ N → 0 ≤ᵐ[Q] (fun ω => X φ (N - j) ω / M.S0 (N - j)) ∧
      ∫⁻ ω, ENNReal.ofReal (H ω / M.S0 N) ∂Q =
        ∫⁻ ω, ENNReal.ofReal (X φ (N - j) ω / M.S0 (N - j)) ∂Q := by
    intro j
    induction j with
    | zero =>
      intro _
      have hHX : H =ᵐ[Q] X φ N := hQP.ae_eq hφ.2
      simp only [Nat.sub_zero]
      refine ⟨?_, lintegral_congr_ae ?_⟩
      · filter_upwards [hHX] with ω hω
        rw [← hω]; exact div_nonneg (hH.2 ω) (hS0pos N le_rfl).le
      · filter_upwards [hHX] with ω hω
        rw [hω]
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      set n := N - (j + 1) with hn
      have hn1 : N - j = n + 1 := by omega
      rw [hn1] at ih1 ih2
      obtain ⟨h1, h2⟩ := hstep n (by omega) ih1
      have hXe : (fun ω => X φ n ω / M.S0 n) =ᵐ[Q] fun ω => Xplus φ n ω / M.S0 n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact Filter.Eventually.of_forall fun ω => by rw [h0]; rfl
        · filter_upwards [hQP.ae_le (hφ.1 n h0 (by omega))] with ω hω
          rw [hω]
      refine ⟨?_, ?_⟩
      · filter_upwards [h1, hXe] with ω a b
        rw [b]; exact a
      · rw [ih2, h2]
        exact lintegral_congr_ae (by filter_upwards [hXe] with ω hω; rw [hω])
  obtain ⟨hnn, hlin⟩ := hind N le_rfl
  simp only [Nat.sub_self] at hnn hlin
  have hS00 : M.S0 0 = 1 := by simp [FinancialMarket.S0]
  simp only [hS00, div_one] at hnn hlin
  -- X φ 0 is constant
  have hX0m : Measurable[M.F 0] (X φ 0) := by
    show Measurable[M.F 0] fun ω => Xplus φ 0 ω
    unfold Xplus
    exact (φ.adapted0 0 M.N_pos).add (Finset.measurable_sum _ fun k _ => φ.adapted 0 M.N_pos k)
  have hconst : ∀ ω ω', X φ 0 ω' = X φ 0 ω := by
    intro ω ω'
    have hm : MeasurableSet[M.F 0] (X φ 0 ⁻¹' {X φ 0 ω}) := hX0m (measurableSet_singleton _)
    rcases M.F_zero _ hm with h | h
    · have : ω ∈ X φ 0 ⁻¹' {X φ 0 ω} := rfl
      rw [h] at this; exact absurd this (Set.notMem_empty _)
    · have : ω' ∈ X φ 0 ⁻¹' {X φ 0 ω} := by rw [h]; trivial
      exact this
  have hHm : Measurable fun ω => H ω / M.S0 N := (hH.1.mono (M.F.le N) le_rfl).div_const _
  have hHnn : ∀ ω, 0 ≤ H ω / M.S0 N := fun ω => div_nonneg (hH.2 ω) (hS0pos N le_rfl).le
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := Q)
    simp [Set.univ_eq_empty_iff.2 h] at this
  have hlin' : ∫⁻ ω, ENNReal.ofReal (H ω / M.S0 N) ∂Q = ENNReal.ofReal (X φ 0 ω₀) := by
    rw [hlin]
    simp_rw [hconst ω₀]
    simp
  have hint : Integrable (fun ω => H ω / M.S0 N) Q := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hHnn), hlin']
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, fun ω => ?_⟩
  have hc0 : 0 ≤ X φ 0 ω₀ := by
    have : ∀ᵐ ω ∂Q, 0 ≤ X φ 0 ω₀ := by
      filter_upwards [hnn] with ω h
      rw [hconst ω₀ ω] at h; exact h
    by_contra hneg
    have : ∀ᵐ ω ∂Q, False := by filter_upwards [this] with ω h; exact hneg h
    simp [ae_iff] at this
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hHnn) hHm.aestronglyMeasurable,
    hlin', ENNReal.toReal_ofReal hc0, hconst ω₀ ω]
