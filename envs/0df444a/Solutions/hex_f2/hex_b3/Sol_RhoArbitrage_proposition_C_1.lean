-- Prove2me | solution 1 for RhoArbitrage.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:18:57.919574+00:00
-- url     : https://prove2.me/submissions/0d7db01b-ccee-4d6a-8921-17227565b699

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_8d.hex_0e.Def_RhoArbitrage_HasFatouOn
import Definitions.hex_4a.hex_cc.Def_RhoArbitrage_Market

open MeasureTheory Filter Topology RhoArbitrage

private lemma const_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (c : ℝ) : (fun _ : Ω => c) ∈ L :=
  hL.bounded_mem (fun _ => c) aestronglyMeasurable_const ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

private lemma R_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : M.R i ∈ L := by
  have h1 : M.R i = (M.S0 i)⁻¹ • (M.S1 i + (fun _ => -M.S0 i)) := by
    ext ω
    simp [Market.R, sub_eq_add_neg, div_eq_inv_mul]
  rw [h1]
  exact hL.smul_mem _ _ (hL.add_mem _ (hM.S1_mem i) _ (const_mem_L hL (-M.S0 i)))

private lemma R_sub_r_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : (fun ω => M.R i ω - M.r) ∈ L := by
  have h1 : (fun ω => M.R i ω - M.r) = M.R i + (fun _ => -M.r) := by
    ext ω; simp [sub_eq_add_neg]
  rw [h1]
  exact hL.add_mem _ (R_mem_L hL hM i) _ (const_mem_L hL (-M.r))

private lemma finset_sum_mem_L {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) : (fun ω => ∑ i ∈ s, f i ω) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert hL.zero_mem; simp
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + (fun ω => ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [h1]
    exact hL.add_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma X_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) : M.X π ∈ L := by
  have h1 : M.X π = fun ω => ∑ i : Fin M.d, (π i • (fun ω => M.R i ω - M.r)) ω := by
    ext ω; simp [Market.X]
  rw [h1]
  exact finset_sum_mem_L hL Finset.univ _ fun i _ => hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i)

private lemma X_smul {Ω : Type*} (M : Market Ω) (t : ℝ) (π : Fin M.d → ℝ) :
    M.X (t • π) = t • M.X π := by
  ext ω
  simp [Market.X, Finset.mul_sum, mul_assoc]

private lemma integral_X {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) :
    ∫ ω, M.X π ω ∂P = ∑ i : Fin M.d, π i * (M.mu P i - M.r) := by
  have hint : ∀ i : Fin M.d, Integrable (fun ω => π i * (M.R i ω - M.r)) P := fun i =>
    hL.integrable _ (hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i))
  calc
    ∫ ω, M.X π ω ∂P
        = ∑ i : Fin M.d, ∫ ω, π i * (M.R i ω - M.r) ∂P := by
          simpa [Market.X] using integral_finsetSum Finset.univ fun i _ => hint i
    _ = ∑ i : Fin M.d, π i * ∫ ω, (M.R i ω - M.r) ∂P := by
          refine Finset.sum_congr rfl fun i _ => integral_const_mul (π i) _
    _ = ∑ i : Fin M.d, π i * (M.mu P i - M.r) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_sub (hL.integrable _ (R_mem_L hL hM i)) (integrable_const M.r),
            integral_const, probReal_univ, one_smul, Market.mu]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal)
    (hρ : IsRiskFunctional P L ρ) (M : Market Ω) (hM : M.Standing P L)
    (hF : HasFatouOn P L M.excessSpace ρ) (c : ℝ) (hc : 0 ≤ c) (πs : ℕ → Fin M.d → ℝ)
    (hunb : ¬ Bornology.IsBounded (Set.range πs)) (hle : ∀ n, ρ (M.X (πs n)) ≤ (c : EReal)) :
    ∃ π : Fin M.d → ℝ, π ≠ 0 ∧ (∀ lam : ℝ, 0 < lam → ρ (lam • M.X π) ≤ (c : EReal)) ∧
      ((∀ n, ∫ ω, M.X (πs n) ω ∂P = 0) → ∫ ω, M.X π ω ∂P = 0) := by
  have hex : ∀ k : ℕ, ∃ n : ℕ, (k + 1 : ℝ) < ‖πs n‖ := by
    intro k
    by_contra h
    push Not at h
    apply hunb
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(k + 1 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using h n
  choose φ hφ using hex
  have hφ_pos : ∀ k, 0 < ‖πs (φ k)‖ := fun k => lt_trans (by positivity) (hφ k)
  let u : ℕ → Fin M.d → ℝ := fun k => (‖πs (φ k)‖⁻¹) • πs (φ k)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : Fin M.d → ℝ) 1 := by
    intro k
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hφ_pos k))]
    exact inv_mul_cancel₀ (hφ_pos k).ne'
  rcases (isCompact_sphere (0 : Fin M.d → ℝ) 1).tendsto_subseq hu_mem with ⟨π, hπ_sphere, ψ, hψ_mono, hψ_lim⟩
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0] at hπ_sphere
    simp at hπ_sphere
  let idx : ℕ → ℕ := fun k => φ (ψ k)
  let a : ℕ → ℝ := fun k => ‖πs (idx k)‖
  let v : ℕ → Fin M.d → ℝ := fun k => u (ψ k)
  have ha_pos : ∀ k, 0 < a k := fun k => hφ_pos (ψ k)
  have ha_tendsto : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop K] with k hk
    have h1 : (K : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast le_trans hk (hψ_mono.id_le k)
    have h2 : (ψ k + 1 : ℝ) < a k := hφ (ψ k)
    linarith
  have hv_norm : ∀ k, ‖v k‖ = 1 := fun k => by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_mem (ψ k)
  refine ⟨π, hπ_ne, ?_, ?_⟩
  · intro lam hlam
    let Xs : ℕ → Ω → ℝ := fun k => lam • M.X (v k)
    have hXs_mem : ∀ k, Xs k ∈ M.excessSpace := fun k => ⟨lam • v k, X_smul M lam (v k)⟩
    have hX_mem : lam • M.X π ∈ M.excessSpace := ⟨lam • π, X_smul M lam π⟩
    let Y : Ω → ℝ := fun ω => ∑ i : Fin M.d, lam * |M.R i ω - M.r|
    have hY_mem : Y ∈ L :=
      finset_sum_mem_L hL Finset.univ _ fun i _ =>
        hL.smul_mem lam _ (hL.abs_mem _ (R_sub_r_mem_L hL hM i))
    have hlim_pw : ∀ᵐ ω ∂P, Tendsto (fun k => Xs k ω) atTop (𝓝 ((lam • M.X π) ω)) := by
      refine Eventually.of_forall fun ω => ?_
      have hcoord : ∀ i : Fin M.d, Tendsto (fun k => v k i) atTop (𝓝 (π i)) := fun i =>
        (continuous_apply i).continuousAt.tendsto.comp hψ_lim
      have hsum : Tendsto (fun k => ∑ i : Fin M.d, v k i * (M.R i ω - M.r)) atTop
          (𝓝 (∑ i : Fin M.d, π i * (M.R i ω - M.r))) :=
        tendsto_finsetSum Finset.univ fun i _ => (hcoord i).mul_const (M.R i ω - M.r)
      simpa [Xs, Market.X] using hsum.const_mul lam
    have hdom : ∀ k, ∀ᵐ ω ∂P, |Xs k ω| ≤ Y ω := by
      intro k
      refine Eventually.of_forall fun ω => ?_
      have hv_le : ∀ i : Fin M.d, |v k i| ≤ 1 := fun i => by
        simpa [hv_norm k, Real.norm_eq_abs] using norm_le_pi_norm (v k) i
      calc
        |Xs k ω| = lam * |∑ i : Fin M.d, v k i * (M.R i ω - M.r)| := by
          simp [Xs, Market.X, abs_mul, abs_of_pos hlam]
        _ ≤ lam * ∑ i : Fin M.d, |v k i * (M.R i ω - M.r)| := by
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hlam.le
        _ = ∑ i : Fin M.d, lam * (|v k i| * |M.R i ω - M.r|) := by
          simp [Finset.mul_sum, abs_mul]
        _ ≤ ∑ i : Fin M.d, lam * |M.R i ω - M.r| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |v k i| * |M.R i ω - M.r| ≤ 1 * |M.R i ω - M.r| :=
            mul_le_mul_of_nonneg_right (hv_le i) (abs_nonneg _)
          simpa using mul_le_mul_of_nonneg_left h1 hlam.le
    have hfatou : ρ (lam • M.X π) ≤ liminf (fun k => ρ (Xs k)) atTop :=
      hF Xs (lam • M.X π) Y hXs_mem hX_mem hY_mem hlim_pw hdom
    have hev : ∀ᶠ k in atTop, ρ (Xs k) ≤ (c : EReal) := by
      filter_upwards [ha_tendsto.eventually (eventually_ge_atTop lam)] with k hk
      have hratio : 1 ≤ a k / lam := (one_le_div hlam).mpr hk
      have hXs_L : Xs k ∈ L := by
        simpa [Xs, ← X_smul] using X_mem_L hL hM (lam • v k)
      have hstar := hρ.star_shaped (Xs k) hXs_L (a k / lam) hratio
      have hsmul_eq : (a k / lam) • Xs k = M.X (πs (idx k)) := by
        calc
          (a k / lam) • Xs k = (a k / lam * lam) • M.X (v k) := by
            simp [Xs, smul_smul]
          _ = a k • M.X ((a k)⁻¹ • πs (idx k)) := by
            rw [div_mul_cancel₀ (a k) hlam.ne']
          _ = M.X (πs (idx k)) := by
            rw [← X_smul, smul_smul, mul_inv_cancel₀ (ha_pos k).ne', one_smul]
      rw [hsmul_eq] at hstar
      have hstep : ((a k / lam : ℝ) : EReal) * ρ (Xs k) ≤ (c : EReal) :=
        le_trans hstar (hle (idx k))
      have hinv_nonneg : 0 ≤ lam / a k := div_nonneg hlam.le (ha_pos k).le
      have hmul := mul_le_mul_of_nonneg_left hstep (EReal.coe_nonneg.mpr hinv_nonneg)
      have hleft : ((lam / a k : ℝ) : EReal) * (((a k / lam : ℝ) : EReal) * ρ (Xs k)) = ρ (Xs k) := by
        rw [← mul_assoc, ← EReal.coe_mul]
        have h1 : (lam / a k) * (a k / lam) = 1 := by
          field_simp [hlam.ne', (ha_pos k).ne']
        rw [h1, EReal.coe_one, one_mul]
      rw [hleft] at hmul
      have hright : ((lam / a k : ℝ) : EReal) * (c : EReal) ≤ (c : EReal) := by
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        have hle1 : lam / a k ≤ 1 := (div_le_one (ha_pos k)).mpr hk
        nlinarith
      exact le_trans hmul hright
    have hliminf_le : liminf (fun k => ρ (Xs k)) atTop ≤ (c : EReal) :=
      liminf_le_of_frequently_le' hev.frequently
    exact le_trans hfatou hliminf_le
  · intro hzero
    have hv_zero : ∀ k, ∫ ω, M.X (v k) ω ∂P = 0 := by
      intro k
      calc
        ∫ ω, M.X (v k) ω ∂P = ∫ ω, (a k)⁻¹ * M.X (πs (idx k)) ω ∂P := by
          simp [v, u, idx, a, X_smul]
        _ = (a k)⁻¹ * ∫ ω, M.X (πs (idx k)) ω ∂P := integral_const_mul _ _
        _ = 0 := by rw [hzero (idx k), mul_zero]
    have hcont : Continuous (fun q : Fin M.d → ℝ => ∑ i : Fin M.d, q i * (M.mu P i - M.r)) :=
      continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hlim_int : Tendsto (fun k => ∫ ω, M.X (v k) ω ∂P) atTop (𝓝 (∫ ω, M.X π ω ∂P)) := by
      simp_rw [integral_X P hL hM]
      exact hcont.continuousAt.tendsto.comp hψ_lim
    have hlim_zero : Tendsto (fun k => ∫ ω, M.X (v k) ω ∂P) atTop (𝓝 (0 : ℝ)) := by
      simp [hv_zero]
    exact tendsto_nhds_unique hlim_int hlim_zero
