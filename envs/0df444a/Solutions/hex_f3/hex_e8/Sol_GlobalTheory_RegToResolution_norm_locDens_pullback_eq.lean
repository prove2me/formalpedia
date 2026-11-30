-- Prove2me | solution 1 for GlobalTheory.RegToResolution.norm_locDens_pullback_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:36:08.824661+00:00
-- url     : https://prove2.me/submissions/21f5d964-b462-488a-ac38-835f792b93b2

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Theorems.hex_41.hex_eb.Thm_GlobalTheory_TruncCoord_padZero_truncCoord
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_RegToResolution_analyticAt_trunc_comp
import Theorems.hex_8d.hex_fc.Thm_GlobalTheory_RegToResolution_padZero_contDiff
import Theorems.hex_b9.hex_9e.Thm_ReciprocityTheory_AnForm_A_maDens_comp
import Theorems.hex_ae.hex_9f.Thm_ReciprocityTheory_AnForm_M_maDens_congr_eventuallyEq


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
theorem _root_.solution {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas d X) (Z : Set X) (ψ : OpenPartialHomeomorph X (Fin d → ℂ))
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (Φ : LocPot X) (j : Fin B.n)
    (w : Fin n → ℂ) (hψ : IsStraightening A Z n ψ) (hZ : Set.range μ ⊆ Z)
    (hw : w ∈ (B.chart j).target) (hwψ : μ ((B.chart j).symm w) ∈ ψ.source)
    (hsm : ∃ O : Set X, IsOpen O ∧ μ ((B.chart j).symm w) ∈ O ∧
      A.SmoothOn O (Φ.φ (μ ((B.chart j).symm w)))) :
    ‖locDens B (fun _ => Φ.pullback μ hμ.1) j w‖ =
      Complex.normSq (ReciprocityTheory.AnForm.A.jacC
        (fun w' => truncCoord n d (ψ (μ ((B.chart j).symm w')))) w).det *
      ‖paramDens n Φ ψ (truncCoord n d (ψ (μ ((B.chart j).symm w))))‖ := by
  obtain ⟨O, hO, hxO, hsmO⟩ := hsm
  set x0 := μ ((B.chart j).symm w) with hx0
  set τ : (Fin n → ℂ) → (Fin n → ℂ) := fun w' => truncCoord n d (ψ (μ ((B.chart j).symm w')))
    with hτ_def
  set g : (Fin n → ℂ) → ℝ := fun z' => Φ.φ x0 (param n ψ z') with hg_def

  have hpar : ∀ w', μ ((B.chart j).symm w') ∈ ψ.source →
      param n ψ (τ w') = μ ((B.chart j).symm w') := by
    intro w' hs
    have hz : μ ((B.chart j).symm w') ∈ Z ∩ ψ.source := ⟨hZ ⟨_, rfl⟩, hs⟩
    rw [hψ.2.2] at hz
    simp only [param, hτ_def]
    rw [padZero_truncCoord _ hz.2, ψ.left_inv hs]
  have hpadτ : padZero n d (τ w) = ψ x0 := by
    have hz : x0 ∈ Z ∩ ψ.source := ⟨hZ ⟨_, rfl⟩, hwψ⟩
    rw [hψ.2.2] at hz
    exact padZero_truncCoord _ hz.2
  have hτa : AnalyticAt ℂ τ w := analyticAt_trunc_comp A Z ψ B μ hμ j w hψ hw hwψ

  obtain ⟨k, hk⟩ := A.cover x0
  have hg2 : ContDiffAt ℝ 2 g (τ w) := by
    have h1 : ContDiffAt ℝ 2 (Φ.φ x0 ∘ (A.chart k).symm) (A.chart k x0) := by
      have hmem : (A.chart k).target ∩ (A.chart k).symm ⁻¹' O ∈ nhds (A.chart k x0) :=
        ((A.chart k).isOpen_inter_preimage_symm hO).mem_nhds
          ⟨(A.chart k).map_source hk, by simp only [Set.mem_preimage, (A.chart k).left_inv hk]; exact hxO⟩
      exact ((hsmO k).contDiffAt hmem).of_le (by first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | exact WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiffAt ℝ 2 (A.chart k ∘ ψ.symm) (ψ x0) := by
      have ha : AnalyticAt ℂ (A.chart k ∘ ψ.symm) (ψ x0) :=
        (hψ.2.1 k).2 _ ⟨ψ.map_source hwψ, by simp only [Set.mem_preimage, ψ.left_inv hwψ]; exact hk⟩
      exact (ha.contDiffAt.restrict_scalars ℝ)
    have h3 : ContDiffAt ℝ 2 ((Φ.φ x0 ∘ (A.chart k).symm) ∘ (A.chart k ∘ ψ.symm) ∘ padZero n d) (τ w) := by
      have h23 : ContDiffAt ℝ 2 ((A.chart k ∘ ψ.symm) ∘ padZero n d) (τ w) := by
        refine ContDiffAt.comp (τ w) ?_ ((padZero_contDiff n d).contDiffAt.of_le le_top)
        rw [hpadτ]; exact h2
      refine ContDiffAt.comp (τ w) ?_ h23
      simp only [Function.comp_apply, hpadτ, ψ.left_inv hwψ]
      exact h1
    refine h3.congr_of_eventuallyEq ?_
    have hopen : IsOpen (padZero n d ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' (A.chart k).source)) :=
      (ψ.isOpen_inter_preimage_symm (A.chart k).open_source).preimage (padZero_contDiff n d).continuous
    filter_upwards [hopen.mem_nhds (show τ w ∈ _ from by
      rw [Set.mem_preimage, hpadτ]
      exact ⟨ψ.map_source hwψ, by simp only [Set.mem_preimage, ψ.left_inv hwψ]; exact hk⟩)] with z hz
    simp only [hg_def, Function.comp_apply, param, (A.chart k).left_inv hz.2]

  have hev : (fun w' => Φ.φ x0 (μ ((B.chart j).symm w'))) =ᶠ[nhds w] g ∘ τ := by
    have hopen : IsOpen ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (μ ⁻¹' ψ.source)) :=
      (B.chart j).isOpen_inter_preimage_symm (ψ.open_source.preimage hμ.1)
    filter_upwards [hopen.mem_nhds ⟨hw, hwψ⟩] with w' hw'
    simp only [Function.comp_apply, hg_def, hpar w' hw'.2]
  have hL : locDens B (fun _ => Φ.pullback μ hμ.1) j w = maDens (fun _ => g) (τ w) *
      Complex.normSq (ReciprocityTheory.AnForm.A.jacC τ w).det := by
    unfold locDens
    refine (maDens_congr_eventuallyEq (fun _ => hev)).trans ?_
    exact ReciprocityTheory.AnForm.A.maDens_comp (fun _ => g) τ w hτa (fun _ => hg2)
  have hP : paramDens n Φ ψ (τ w) = maDens (fun _ => g) (τ w) := by
    unfold paramDens
    rw [hpar w hwψ]
  rw [hL, hP, norm_mul, Real.norm_of_nonneg (Complex.normSq_nonneg _), mul_comm]
end GlobalTheory.RegToResolution
