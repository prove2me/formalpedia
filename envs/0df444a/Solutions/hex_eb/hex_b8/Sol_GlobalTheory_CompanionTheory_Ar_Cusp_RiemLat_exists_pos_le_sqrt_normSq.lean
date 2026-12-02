-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat.exists_pos_le_sqrt_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:15:50.293152+00:00
-- url     : https://prove2.me/submissions/9eed1f74-5626-4d80-b441-c0725efadafa

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_f0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBounds
import Theorems.hex_6d.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_normSq_nonneg_bis
import Theorems.hex_7c.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_integral_form_sq_le_mul_normSq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder InnerProductSpace
open GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
theorem _root_.solution : ∃ c : ℝ, 0 < c ∧ ∀ v : Λ, v ≠ 0 → c ≤ √(R.normSq v) := by
  haveI := R.free
  haveI := R.fin
  let e := Module.finBasis ℤ Λ
  set S : ℝ := 1 + ∑ i, √(R.normSq (e i)) with hS
  have hS0 : 0 < S := by
    have : 0 ≤ ∑ i, √(R.normSq (e i)) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    linarith
  refine ⟨1 / S, by positivity, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, R.form v (e i) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hv
    apply R.unimod.1
    rw [map_zero]
    exact e.ext (by simpa using hall)
  have h1 : (1 : ℝ) ≤ ((R.form v (e i) : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (R.form v (e i)) ^ 2 := by
      have := Int.one_le_abs hi
      nlinarith [sq_abs (R.form v (e i))]
    exact_mod_cast this
  have h2 := h1.trans (R.integral_form_sq_le_mul_normSq v (e i))
  have h3 : √(R.normSq (e i)) ≤ S := by
    have : √(R.normSq (e i)) ≤ ∑ j, √(R.normSq (e j)) :=
      Finset.single_le_sum (f := fun j => √(R.normSq (e j))) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
    linarith
  have h4 : (1 : ℝ) ≤ √(R.normSq v) * √(R.normSq (e i)) := by
    rw [← Real.sqrt_mul (R.normSq_nonneg_bis v)]
    exact Real.one_le_sqrt.2 h2
  rw [div_le_iff₀ hS0]
  calc (1 : ℝ) ≤ √(R.normSq v) * √(R.normSq (e i)) := h4
    _ ≤ √(R.normSq v) * S := by gcongr
end GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
