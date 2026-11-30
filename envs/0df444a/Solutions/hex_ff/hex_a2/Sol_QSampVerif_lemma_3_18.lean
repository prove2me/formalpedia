-- Prove2me | solution 1 for QSampVerif.lemma_3_18
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:43:30.063938+00:00
-- url     : https://prove2.me/submissions/270d3dad-c02d-4aad-ac73-3088d09ae7db

import Mathlib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory

private lemma qs_trunc_step {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (N n : ℕ) (hn : n < N) (B D : ℕ → Ω → ℝ)
    (hB : ∀ k, k ≤ N → StronglyMeasurable[ℱ k] (B k))
    (hD : ∀ k, k ≤ N → StronglyMeasurable[ℱ k] (D k))
    (s v : ℝ) (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → k ≤ N → 0 < c k)
    (hint : ∀ k, 1 ≤ k → k ≤ N →
      Integrable (fun ω => Real.exp (s * (B k ω - B (k - 1) ω) - v * (D k ω - D (k - 1) ω))) P)
    (hinc : ∀ k, 1 ≤ k → k ≤ N →
      P[fun ω => Real.exp (s * (B k ω - B (k - 1) ω) - v * (D k ω - D (k - 1) ω)) | ℱ (k - 1)]
        ≤ᵐ[P] fun _ => c k)
    (hMn_int : Integrable (fun ω =>
      Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i) P) :
    ∀ S : Set Ω, MeasurableSet[ℱ n] S →
      ∫⁻ ω in S, ENNReal.ofReal
        (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) ∂P ≤
      ENNReal.ofReal (∫ ω in S,
        Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i ∂P) := by
  intro S hS
  let Mn : Ω → ℝ := fun ω => Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i
  let Y : Ω → ℝ := fun ω =>
    Real.exp (s * (B (n + 1) ω - B n ω) - v * (D (n + 1) ω - D n ω))
  have hc_pos : 0 < c (n + 1) := hc (n + 1) (by omega) hn
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 n, c i :=
    Finset.prod_pos fun i hi => hc i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
  have hMn_nn : ∀ ω, 0 ≤ Mn ω := fun ω => div_nonneg (Real.exp_pos _).le hprod_pos.le
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω => (Real.exp_pos _).le
  have hY_int : Integrable Y P := by
    have h := hint (n + 1) (by omega) hn
    simpa [Y] using h
  have hY_inc : P[Y | ℱ n] ≤ᵐ[P] fun _ => c (n + 1) := by
    have h := hinc (n + 1) (by omega) hn
    simpa [Y] using h
  have hMn_smeas : StronglyMeasurable[ℱ n] Mn := by
    have hB_n : StronglyMeasurable[ℱ n] (B n) := hB n hn.le
    have hD_n : StronglyMeasurable[ℱ n] (D n) := hD n hn.le
    exact (Real.continuous_exp.comp_stronglyMeasurable
      ((hB_n.const_mul s).sub (hD_n.const_mul v))).mul_const _
  have hY_meas : Measurable Y := by
    have hB1 : Measurable (B (n + 1)) := ((hB (n + 1) hn).mono (ℱ.le (n + 1))).measurable
    have hB0 : Measurable (B n) := ((hB n hn.le).mono (ℱ.le n)).measurable
    have hD1 : Measurable (D (n + 1)) := ((hD (n + 1) hn).mono (ℱ.le (n + 1))).measurable
    have hD0 : Measurable (D n) := ((hD n hn.le).mono (ℱ.le n)).measurable
    exact Real.continuous_exp.measurable.comp
      (((hB1.sub hB0).const_mul s).sub ((hD1.sub hD0).const_mul v))
  have h_sup : ∀ K : ℕ,
      ∫⁻ ω in S, ENNReal.ofReal (min (Mn ω) (K : ℝ) * (Y ω / c (n + 1))) ∂P ≤
        ENNReal.ofReal (∫ ω in S, Mn ω ∂P) := by
    intro K
    let W : Ω → ℝ := Set.indicator S (fun ω => min (Mn ω) (K : ℝ))
    have hW_smeas : StronglyMeasurable[ℱ n] W :=
      StronglyMeasurable.indicator
        ((continuous_id.min continuous_const).comp_stronglyMeasurable hMn_smeas) hS
    have hW_nn : ∀ ω, 0 ≤ W ω := fun ω => by
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω, hMn_nn ω, Nat.cast_nonneg]
      · simp [hω]
    have hW_le_K : ∀ ω, ‖W ω‖ ≤ (K : ℝ) := fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn ω)]
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω, Nat.cast_nonneg]
    have hW_int : Integrable W P :=
      Integrable.of_bound (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable (K : ℝ)
        (Filter.Eventually.of_forall hW_le_K)
    have hW_le_ind : ∀ ω, W ω ≤ Set.indicator S Mn ω := fun ω => by
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω]
    have hYc_int : Integrable (fun ω => Y ω / c (n + 1)) P := hY_int.div_const _
    have hWY_int : Integrable (fun ω => W ω * (Y ω / c (n + 1))) P :=
      hYc_int.bdd_mul (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable
        (Filter.Eventually.of_forall hW_le_K)
    have h_boch : ∫ ω, W ω * (Y ω / c (n + 1)) ∂P ≤ ∫ ω in S, Mn ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ n) hW_smeas hWY_int hYc_int
      have hce_div : P[fun ω => Y ω / c (n + 1) | ℱ n] =ᵐ[P]
          fun ω => P[Y | ℱ n] ω / c (n + 1) := by
        have hY_eq : (fun ω => Y ω / c (n + 1)) = (c (n + 1))⁻¹ • Y := by
          ext ω; simp [div_eq_inv_mul]
        rw [hY_eq]
        filter_upwards [condExp_smul (m := ℱ n) (μ := P) (c (n + 1))⁻¹ Y] with ω hω
        simpa [div_eq_inv_mul] using hω
      have hce_le : ∀ᵐ ω ∂P, W ω * (P[fun ω => Y ω / c (n + 1) | ℱ n]) ω ≤ W ω := by
        filter_upwards [hY_inc, hce_div] with ω hω hdiv
        rw [hdiv]
        have h1 : P[Y | ℱ n] ω / c (n + 1) ≤ 1 := (div_le_one hc_pos).mpr hω
        calc W ω * (P[Y | ℱ n] ω / c (n + 1)) ≤ W ω * 1 :=
              mul_le_mul_of_nonneg_left h1 (hW_nn ω)
          _ = W ω := mul_one _
      have hW_ce_int : Integrable (fun ω => W ω * (P[fun ω => Y ω / c (n + 1) | ℱ n]) ω) P :=
        integrable_condExp.congr hpull
      calc ∫ ω, W ω * (Y ω / c (n + 1)) ∂P
          = ∫ ω, P[fun ω => W ω * (Y ω / c (n + 1)) | ℱ n] ω ∂P :=
            (integral_condExp (ℱ.le n)).symm
        _ = ∫ ω, W ω * (P[fun ω => Y ω / c (n + 1) | ℱ n]) ω ∂P :=
            integral_congr_ae hpull
        _ ≤ ∫ ω, W ω ∂P := integral_mono_ae hW_ce_int hW_int hce_le
        _ ≤ ∫ ω, Set.indicator S Mn ω ∂P :=
            integral_mono hW_int (hMn_int.indicator (ℱ.le n S hS)) hW_le_ind
        _ = ∫ ω in S, Mn ω ∂P := integral_indicator (ℱ.le n S hS)
    have hWY_nn : ∀ ω, 0 ≤ W ω * (Y ω / c (n + 1)) := fun ω =>
      mul_nonneg (hW_nn ω) (div_nonneg (hY_nn ω) hc_pos.le)
    have h_lhs_eq : ∫⁻ ω in S, ENNReal.ofReal (min (Mn ω) (K : ℝ) * (Y ω / c (n + 1))) ∂P =
        ENNReal.ofReal (∫ ω, W ω * (Y ω / c (n + 1)) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hWY_int (Filter.Eventually.of_forall hWY_nn)]
      rw [← lintegral_indicator (ℱ.le n S hS)]
      congr 1
      ext ω
      dsimp [W]
      by_cases hω : ω ∈ S
      · simp [hω]
      · simp [hω]
    rw [h_lhs_eq]
    exact ENNReal.ofReal_le_ofReal h_boch
  let g : ℕ → Ω → ENNReal := fun K ω => ENNReal.ofReal (min (Mn ω) (K : ℝ) * (Y ω / c (n + 1)))
  have hg_meas : ∀ K, Measurable (g K) := fun K =>
    (((((hMn_smeas.mono (ℱ.le n)).measurable.min measurable_const).mul
      (hY_meas.div_const _))).ennreal_ofReal)
  have hg_mono : Monotone g := by
    intro K₁ K₂ hK ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (div_nonneg (hY_nn ω) hc_pos.le))
    exact min_le_min_left (Mn ω) (Nat.cast_le.mpr hK)
  have hg_sup : (⨆ K : ℕ, g K) = fun ω =>
      ENNReal.ofReal (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) := by
    ext ω
    rw [iSup_apply]
    have hprod_succ : ∏ i ∈ Finset.Icc 1 (n + 1), c i = (∏ i ∈ Finset.Icc 1 n, c i) * c (n + 1) := by
      have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i; simp; omega
      rw [h1, Finset.prod_insert (by simp), mul_comm]
    have hM1_eq : Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) /
          ∏ i ∈ Finset.Icc 1 (n + 1), c i = Mn ω * (Y ω / c (n + 1)) := by
      dsimp [Mn, Y]
      rw [hprod_succ, div_mul_div_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hM1_eq]
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Mn ω)
    refine le_antisymm (iSup_le fun K => ?_) ?_
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (div_nonneg (hY_nn ω) hc_pos.le))
    · have hle := le_iSup (fun K => g K ω) K₀
      have heq : g K₀ ω = ENNReal.ofReal (Mn ω * (Y ω / c (n + 1))) := by
        dsimp [g]
        rw [min_eq_left hK₀]
      rwa [heq] at hle
  calc ∫⁻ ω in S, ENNReal.ofReal
        (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) ∂P
      = ∫⁻ ω in S, (⨆ K : ℕ, g K ω) ∂P := by
          congr 1; ext ω; have h := (congr_fun hg_sup ω).symm; rwa [iSup_apply] at h
    _ = ⨆ K : ℕ, ∫⁻ ω in S, g K ω ∂P := lintegral_iSup hg_meas hg_mono
    _ ≤ ENNReal.ofReal (∫ ω in S, Mn ω ∂P) := iSup_le h_sup

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (N : ℕ) (B D : ℕ → Ω → ℝ)
    (hB : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (B n))
    (hD : ∀ n, n ≤ N → StronglyMeasurable[ℱ n] (D n))
    (hB0 : B 0 = 0) (hD0 : D 0 = 0) (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (c : ℕ → ℝ)
    (hc : ∀ n, 1 ≤ n → n ≤ N → 0 < c n)
    (hint : ∀ n, 1 ≤ n → n ≤ N →
      Integrable (fun ω => Real.exp (s * (B n ω - B (n - 1) ω) - v * (D n ω - D (n - 1) ω))) P)
    (hinc : ∀ n, 1 ≤ n → n ≤ N →
      P[fun ω => Real.exp (s * (B n ω - B (n - 1) ω) - v * (D n ω - D (n - 1) ω)) | ℱ (n - 1)]
        ≤ᵐ[P] fun _ => c n) :
    ((∀ n ω, 0 ≤ Real.exp (s * B (min n N) ω - v * D (min n N) ω) /
        ∏ i ∈ Finset.Icc 1 (min n N), c i) ∧
      Supermartingale (fun n ω => Real.exp (s * B (min n N) ω - v * D (min n N) ω) /
        ∏ i ∈ Finset.Icc 1 (min n N), c i) ℱ P) ∧
    ∀ (h : ℝ) (A : Set Ω), MeasurableSet[ℱ N] A → A ⊆ {ω | D N ω ≤ h} →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * B N ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n) := by
  have _ := hs
  let M : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (s * B (min n N) ω - v * D (min n N) ω) / ∏ i ∈ Finset.Icc 1 (min n N), c i
  have hprod_pos : ∀ k ≤ N, 0 < ∏ i ∈ Finset.Icc 1 k, c i := fun k hk =>
    Finset.prod_pos fun i hi => hc i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hk)
  have hM_nn : ∀ n ω, 0 ≤ M n ω := fun n ω =>
    div_nonneg (Real.exp_pos _).le (hprod_pos (min n N) (min_le_right n N)).le
  have hM_adapted : StronglyAdapted ℱ M := by
    intro n
    have hBn : StronglyMeasurable[ℱ n] (B (min n N)) :=
      (hB (min n N) (min_le_right n N)).mono (ℱ.mono (min_le_left n N))
    have hDn : StronglyMeasurable[ℱ n] (D (min n N)) :=
      (hD (min n N) (min_le_right n N)).mono (ℱ.mono (min_le_left n N))
    exact (Real.continuous_exp.comp_stronglyMeasurable
      ((hBn.const_mul s).sub (hDn.const_mul v))).mul_const _
  have hM_unstop_int : ∀ n ≤ N, Integrable (fun ω =>
      Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i) P := by
    intro n hn
    induction n with
    | zero =>
      simp [hB0, hD0]
    | succ n ih =>
      have hn' : n < N := hn
      have hMn := ih hn'.le
      have htrunc := qs_trunc_step P ℱ N n hn' B D hB hD s v c hc hint hinc hMn Set.univ
        MeasurableSet.univ
      have hMn1_smeas : StronglyMeasurable (fun ω =>
          Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) := by
        have hB1 : StronglyMeasurable (B (n + 1)) := (hB (n + 1) hn).mono (ℱ.le (n + 1))
        have hD1 : StronglyMeasurable (D (n + 1)) := (hD (n + 1) hn).mono (ℱ.le (n + 1))
        exact (Real.continuous_exp.comp_stronglyMeasurable
          ((hB1.const_mul s).sub (hD1.const_mul v))).mul_const _
      refine ⟨hMn1_smeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω =>
        div_nonneg (Real.exp_pos _).le (hprod_pos (n + 1) hn).le)]
      have hlt : ∫⁻ ω in Set.univ, ENNReal.ofReal
            (Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i) ∂P < ⊤ :=
        htrunc.trans_lt ENNReal.ofReal_lt_top
      simpa using hlt
  have hM_int : ∀ n, Integrable (M n) P := fun n => by
    simpa [M] using hM_unstop_int (min n N) (min_le_right n N)
  have hM_step : ∀ n, P[M (n + 1) | ℱ n] ≤ᵐ[P] M n := by
    intro n
    by_cases hn : n < N
    · have hS_le : ∀ S : Set Ω, MeasurableSet[ℱ n] S →
          ∫ ω in S, M (n + 1) ω ∂P ≤ ∫ ω in S, M n ω ∂P := by
        intro S hS
        have htrunc := qs_trunc_step P ℱ N n hn B D hB hD s v c hc hint hinc
          (hM_unstop_int n hn.le) S hS
        have hMn1_eq : ∀ ω, M (n + 1) ω =
            Real.exp (s * B (n + 1) ω - v * D (n + 1) ω) / ∏ i ∈ Finset.Icc 1 (n + 1), c i := fun ω => by
          simp [M, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
        have hMn_eq : ∀ ω, M n ω =
            Real.exp (s * B n ω - v * D n ω) / ∏ i ∈ Finset.Icc 1 n, c i := fun ω => by
          simp [M, Nat.min_eq_left hn.le]
        simp_rw [← hMn1_eq, ← hMn_eq] at htrunc
        have h_ofReal : ENNReal.ofReal (∫ ω in S, M (n + 1) ω ∂P) =
            ∫⁻ ω in S, ENNReal.ofReal (M (n + 1) ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal (hM_int (n + 1)).integrableOn
            (Filter.Eventually.of_forall fun ω => hM_nn (n + 1) ω)
        rw [← h_ofReal] at htrunc
        exact (ENNReal.ofReal_le_ofReal_iff
          (setIntegral_nonneg (ℱ.le n S hS) fun ω _ => hM_nn n ω)).mp htrunc
      let g : Ω → ℝ := fun ω => P[M (n + 1) | ℱ n] ω - M n ω
      have hg_smeas : StronglyMeasurable[ℱ n] g :=
        stronglyMeasurable_condExp.sub (hM_adapted n)
      have hg_int : Integrable g P := integrable_condExp.sub (hM_int n)
      let S : Set Ω := {ω | 0 < g ω}
      have hS_meas : MeasurableSet[ℱ n] S :=
        (@stronglyMeasurable_const _ _ (ℱ n) _ _).measurableSet_lt hg_smeas
      have hS_int_le : ∫ ω in S, g ω ∂P ≤ 0 := by
        have hce := setIntegral_condExp (ℱ.le n) (hM_int (n + 1)) hS_meas
        have hsub : ∫ ω in S, g ω ∂P = ∫ ω in S, P[M (n + 1) | ℱ n] ω ∂P - ∫ ω in S, M n ω ∂P :=
          integral_sub integrable_condExp.integrableOn (hM_int n).integrableOn
        rw [hsub, hce]
        linarith [hS_le S hS_meas]
      have hS_ind_le : ∫ ω, Set.indicator S g ω ∂P ≤ 0 := by
        rwa [integral_indicator (ℱ.le n S hS_meas)]
      have hS_ind_nn : ∀ ω, 0 ≤ Set.indicator S g ω := fun ω => by
        by_cases hω : ω ∈ S
        · simp [hω, hω.out.le]
        · simp [hω]
      have hS_ind_int : Integrable (Set.indicator S g) P := hg_int.indicator (ℱ.le n S hS_meas)
      have hS_ae0 : Set.indicator S g =ᵐ[P] 0 := by
        have heq0 : ∫ ω, Set.indicator S g ω ∂P = 0 :=
          le_antisymm hS_ind_le (integral_nonneg hS_ind_nn)
        exact (integral_eq_zero_iff_of_nonneg hS_ind_nn hS_ind_int).mp heq0
      filter_upwards [hS_ae0] with ω hω
      by_contra hgt
      have hlt : 0 < g ω := sub_pos.mpr (lt_of_not_ge hgt)
      have hmem : ω ∈ S := hlt
      simp only [Pi.zero_apply, Set.indicator_of_mem hmem] at hω
      exact hlt.ne' hω
    · have hN_le : N ≤ n := le_of_not_gt hn
      have hMeq : M (n + 1) = M n := by
        ext ω
        simp [M, Nat.min_eq_right hN_le, Nat.min_eq_right (hN_le.trans (Nat.le_succ n))]
      rw [hMeq, condExp_of_stronglyMeasurable (ℱ.le n) (hM_adapted n) (hM_int n)]
  have hM_super : Supermartingale M ℱ P := supermartingale_nat hM_adapted hM_int hM_step
  refine ⟨⟨hM_nn, hM_super⟩, ?_⟩
  intro h A hA hAD
  have hM_exp : ∫ ω, M N ω ∂P ≤ 1 := by
    have h0N := hM_super.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
    have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, hB0, hD0]
    simp only [Measure.restrict_univ] at h0N
    simpa [hM0] using h0N
  have hprodN_pos : 0 < ∏ i ∈ Finset.Icc 1 N, c i := hprod_pos N le_rfl
  let K : ℝ := Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n
  have hK_nn : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hprodN_pos.le
  have hpt : ∀ ω ∈ A, ENNReal.ofReal (Real.exp (s * B N ω)) ≤ ENNReal.ofReal K * ENNReal.ofReal (M N ω) := by
    intro ω hω
    rw [← ENNReal.ofReal_mul hK_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hDle : D N ω ≤ h := hAD hω
    have hvle : v * D N ω ≤ v * h := mul_le_mul_of_nonneg_left hDle hv
    have hMN_eq : K * M N ω = Real.exp (s * B N ω + v * (h - D N ω)) := by
      dsimp [K, M]
      rw [min_self]
      calc (Real.exp (v * h) * ∏ n ∈ Finset.Icc 1 N, c n) *
            (Real.exp (s * B N ω - v * D N ω) / ∏ i ∈ Finset.Icc 1 N, c i)
          = (Real.exp (v * h) * Real.exp (s * B N ω - v * D N ω)) *
              ((∏ i ∈ Finset.Icc 1 N, c i) / (∏ i ∈ Finset.Icc 1 N, c i)) := by ring
        _ = Real.exp (v * h) * Real.exp (s * B N ω - v * D N ω) := by
              rw [div_self hprodN_pos.ne', mul_one]
        _ = Real.exp (s * B N ω + v * (h - D N ω)) := by
              rw [← Real.exp_add]; congr 1; ring
    rw [hMN_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * B N ω)) ∂P
      ≤ ∫⁻ ω in A, ENNReal.ofReal K * ENNReal.ofReal (M N ω) ∂P :=
        lintegral_mono_ae (ae_restrict_of_forall_mem (ℱ.le N A hA) hpt)
    _ = ENNReal.ofReal K * ∫⁻ ω in A, ENNReal.ofReal (M N ω) ∂P :=
        lintegral_const_mul _ (((hM_adapted N).mono (ℱ.le N)).measurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (M N ω) ∂P :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    _ = ENNReal.ofReal K * ENNReal.ofReal (∫ ω, M N ω ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hM_int N) (Filter.Eventually.of_forall (hM_nn N))]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal 1 :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hM_exp) zero_le
    _ = ENNReal.ofReal K := by simp
