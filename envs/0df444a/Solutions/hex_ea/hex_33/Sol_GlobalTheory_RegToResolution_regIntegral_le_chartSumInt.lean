-- Prove2me | solution 1 for GlobalTheory.RegToResolution.regIntegral_le_chartSumInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:25.766403+00:00
-- url     : https://prove2.me/submissions/22ecf796-fef5-426b-9503-701a41188fbe

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Theorems.hex_30.hex_2d.Thm_GlobalTheory_TruncCoord_truncCoord_padZero
import Theorems.hex_41.hex_eb.Thm_GlobalTheory_TruncCoord_padZero_truncCoord
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_RegToResolution_analyticAt_trunc_comp
import Theorems.hex_f3.hex_e8.Thm_GlobalTheory_RegToResolution_norm_locDens_pullback_eq
import Theorems.hex_ce.hex_63.Thm_GlobalTheory_RegToResolution_volume_param_preimage_null
import Theorems.hex_3a.hex_4a.Thm_GlobalTheory_RegToResolution_measurableSet_inter_preimage
import Theorems.hex_c0.hex_14.Thm_ReciprocityTheory_AnForm_A_det_fderiv_real_eq_normSq
import Theorems.hex_b3.hex_7a.Thm_ReciprocityTheory_AnForm_M_isClosed_of_isAnalyticSubset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section
namespace GlobalTheory.RegToResolution
theorem _root_.solution :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (Z : Set X) (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (S V : Set X),
    Set.range μ = Z → A.IsAnalyticSubset S → Z ⊆ closure (Z \ S) → Set.InjOn μ (μ ⁻¹' S)ᶜ →
    (∀ y, y ∉ μ ⁻¹' S → ∀ j, y ∈ (B.chart j).source → ∀ v : Fin n → ℂ,
      fderiv ℂ (fun w => A.chart (chartIdx A (μ y)) (μ ((B.chart j).symm w))) (B.chart j y) v = 0 →
        v = 0) →
    (∀ y, ∃ χ : OpenPartialHomeomorph Y (Fin n → ℂ), IsCompatChart B χ ∧ y ∈ χ.source ∧
      ∃ J : Finset (Fin n), μ ⁻¹' S ∩ χ.source = {w ∈ χ.source | ∃ a ∈ J, χ w a = 0}) →
    ∀ Φ : LocPot X, (∀ x, x ∉ V → ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ Φ.U x ∧ A.SmoothOn O (Φ.φ x)) →
    ∀ f : X → ℝ≥0∞,
    regIntegral A Z n Φ (regularLocus A Z n \ V) f ≤
      chartSumInt B (Φ.pullback μ hμ.1) (μ ⁻¹' V)ᶜ (fun y => f (μ y)) := by
  intro d X _ _ _ A Z n Y _ _ _ B μ hμ S V hrange hS hdense hinj _ _ Φ hΦ f
  have hSc : IsClosed S := isClosed_of_isAnalyticSubset A hS
  unfold regIntegral
  refine iSup_le fun k => iSup_le fun ψ => iSup_le fun Bp => iSup_le fun hP => ?_

  set m : Fin B.n → (Fin n → ℂ) → X := fun j w => μ ((B.chart j).symm w) with hm_def
  set τ : Fin k → Fin B.n → (Fin n → ℂ) → (Fin n → ℂ) :=
    fun i j w => truncCoord n d (ψ i (m j w)) with hτ_def
  set E : Fin k → Fin B.n → Set (Fin n → ℂ) := fun i j =>
    (B.chart j).target ∩ m j ⁻¹' ((ψ i).source ∩ Sᶜ) ∩ τ i j ⁻¹' Bp i with hE_def
  set N : Fin k → Set (Fin n → ℂ) :=
    fun i => {z | padZero n d z ∈ (ψ i).target ∧ param n (ψ i) z ∈ S} with hN_def
  set F : Fin k → (Fin n → ℂ) → ℝ≥0∞ :=
    fun i z => f (param n (ψ i) z) * ‖paramDens n Φ (ψ i) z‖ₑ with hF_def
  set G : Fin B.n → (Fin n → ℂ) → ℝ≥0∞ :=
    fun j w => f (m j w) * ‖locDens B (fun _ => Φ.pullback μ hμ.1) j w‖ₑ with hG_def
  have hψ : ∀ i, IsStraightening A Z n (ψ i) := hP.1
  have hmc : ∀ j, ContinuousOn (m j) (B.chart j).target := fun j =>
    hμ.1.comp_continuousOn (B.chart j).continuousOn_symm

  have hparam : ∀ i j w, m j w ∈ (ψ i).source → param n (ψ i) (τ i j w) = m j w := by
    intro i j w hs
    have hZ : m j w ∈ Z ∩ (ψ i).source := ⟨hrange ▸ ⟨_, rfl⟩, hs⟩
    rw [(hψ i).2.2] at hZ
    simp only [param, hτ_def]
    rw [padZero_truncCoord _ hZ.2, (ψ i).left_inv hs]
  have hOpen : ∀ i j, IsOpen ((B.chart j).target ∩ m j ⁻¹' ((ψ i).source ∩ Sᶜ)) := fun i j =>
    (hmc j).isOpen_inter_preimage (B.chart j).open_target
      ((ψ i).open_source.inter hSc.isOpen_compl)
  have hmeas : ∀ i j, MeasurableSet (E i j) := by
    intro i j
    refine measurableSet_inter_preimage (hOpen i j) ?_ (hP.2.1 i)
    refine (truncCoord n d).continuous.comp_continuousOn ?_
    exact (ψ i).continuousOn.comp ((hmc j).mono Set.inter_subset_left)
      (fun w hw => hw.2.1)
  have hinjE : ∀ i j, Set.InjOn (τ i j) (E i j) := by
    intro i j w₁ h₁ w₂ h₂ heq
    have e₁ := hparam i j w₁ h₁.1.2.1
    have e₂ := hparam i j w₂ h₂.1.2.1
    have hme : m j w₁ = m j w₂ := by rw [← e₁, ← e₂, heq]
    have hy : (B.chart j).symm w₁ = (B.chart j).symm w₂ :=
      hinj (fun h => h₁.1.2.2 h) (fun h => h₂.1.2.2 h) hme
    exact (B.chart j).symm.injOn h₁.1.1 h₂.1.1 hy
  have han : ∀ i j, ∀ w ∈ E i j, AnalyticAt ℂ (τ i j) w := fun i j w hw =>
    analyticAt_trunc_comp A Z (ψ i) B μ hμ j w (hψ i) hw.1.1 hw.1.2.1
  have hnotV : ∀ i j, ∀ w ∈ E i j, m j w ∉ V := by
    intro i j w hw
    have h := ((hP.2.2.1 i (τ i j w) hw.2).2).2
    rwa [hparam i j w hw.1.2.1] at h
  have hdens : ∀ i j, ∀ w ∈ E i j,
      ENNReal.ofReal (Complex.normSq (ReciprocityTheory.AnForm.A.jacC (τ i j) w).det) * F i (τ i j w) =
        G j w := by
    intro i j w hw
    obtain ⟨O, hO, hxO, -, hsm⟩ := hΦ (m j w) (hnotV i j w hw)
    have h := norm_locDens_pullback_eq A Z (ψ i) B μ hμ Φ j w (hψ i) hrange.le hw.1.1 hw.1.2.1
      ⟨O, hO, hxO, hsm⟩
    simp only [hF_def, hG_def]
    rw [hparam i j w hw.1.2.1, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, h,
      ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    ring
  have hcov : ∀ i, Bp i \ N i ⊆ ⋃ j, τ i j '' E i j := by
    intro i z ⟨hzB, hzN⟩
    have hzt := (hP.2.2.1 i z hzB).1
    have hzS : param n (ψ i) z ∉ S := fun h => hzN ⟨hzt, h⟩
    obtain ⟨y, hy⟩ : param n (ψ i) z ∈ Set.range μ :=
      hrange ▸ (hP.2.2.1 i z hzB).2.1.1
    obtain ⟨j, hj⟩ := B.cover y
    have hmw : m j (B.chart j y) = param n (ψ i) z := by
      simp only [hm_def, (B.chart j).left_inv hj, hy]
    have hsrc : param n (ψ i) z ∈ (ψ i).source := (ψ i).map_target hzt
    have hτw : τ i j (B.chart j y) = z := by
      simp only [hτ_def, hmw, param, (ψ i).right_inv hzt]
      exact truncCoord_padZero (hψ i).1 z
    refine Set.mem_iUnion.2 ⟨j, B.chart j y, ⟨⟨(B.chart j).map_source hj, ?_⟩, ?_⟩, hτw⟩
    · rw [Set.mem_preimage, hmw]; exact ⟨hsrc, hzS⟩
    · rw [Set.mem_preimage, hτw]; exact hzB
  have hdisj : ∀ j, Pairwise (Function.onFun Disjoint fun i => E i j) := by
    intro j i i' hii'
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    have h1 : m j w ∈ param n (ψ i) '' Bp i := ⟨_, hw.2, hparam i j w hw.1.2.1⟩
    have h2 : m j w ∈ param n (ψ i') '' Bp i' := ⟨_, hw'.2, hparam i' j w hw'.1.2.1⟩
    exact Set.disjoint_left.1 (hP.2.2.2 hii') h1 h2
  have hsub : ∀ j, (⋃ i, E i j) ⊆ (B.chart j).target ∩ (B.chart j).symm ⁻¹' (μ ⁻¹' V)ᶜ := by
    intro j w hw
    obtain ⟨i, hw⟩ := Set.mem_iUnion.1 hw
    exact ⟨hw.1.1, hnotV i j w hw⟩

  have hpiece : ∀ i, ∫⁻ z in Bp i, F i z ≤ ∑ j, ∫⁻ w in E i j, G j w := by
    intro i
    have hN0 : volume (N i) = 0 :=
      volume_param_preimage_null A Z n (ψ i) S (hψ i) hS hdense
    calc ∫⁻ z in Bp i, F i z = ∫⁻ z in Bp i \ N i, F i z :=
          (setLIntegral_congr (diff_null_ae_eq_self hN0)).symm
      _ ≤ ∫⁻ z in ⋃ j, τ i j '' E i j, F i z := lintegral_mono_set (hcov i)
      _ ≤ ∑' j, ∫⁻ z in τ i j '' E i j, F i z := lintegral_iUnion_le _ _
      _ = ∑ j, ∫⁻ z in τ i j '' E i j, F i z := tsum_fintype _
      _ = ∑ j, ∫⁻ w in E i j, G j w := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hmeas i j)
            (fun w hw => ((han i j w hw).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
            (hinjE i j) (F i)]
          refine setLIntegral_congr_fun (hmeas i j) fun w hw => ?_
          rw [ReciprocityTheory.AnForm.A.det_fderiv_real_eq_normSq _ _ (han i j w hw).differentiableAt,
            abs_of_nonneg (Complex.normSq_nonneg _)]
          exact hdens i j w hw
  calc ∑ i, ∫⁻ z in Bp i, f (param n (ψ i) z) * ‖paramDens n Φ (ψ i) z‖ₑ
        = ∑ i, ∫⁻ z in Bp i, F i z := rfl
    _ ≤ ∑ i, ∑ j, ∫⁻ w in E i j, G j w := Finset.sum_le_sum fun i _ => hpiece i
    _ = ∑ j, ∑ i, ∫⁻ w in E i j, G j w := Finset.sum_comm
    _ = ∑ j, ∫⁻ w in ⋃ i, E i j, G j w := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_iUnion (fun i => hmeas i j) (hdisj j), tsum_fintype]
    _ ≤ ∑ j, ∫⁻ w in (B.chart j).target ∩ (B.chart j).symm ⁻¹' (μ ⁻¹' V)ᶜ, G j w :=
        Finset.sum_le_sum fun j _ => lintegral_mono_set (hsub j)
    _ = chartSumInt B (Φ.pullback μ hμ.1) (μ ⁻¹' V)ᶜ (fun y => f (μ y)) := rfl
end GlobalTheory.RegToResolution
