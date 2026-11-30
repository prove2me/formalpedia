-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointChart_chartPrimeB_isMaximal_55c2a7ed2e6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:46:07.110217+00:00
-- url     : https://prove2.me/submissions/8537880d-b5b1-44e9-a6fc-6155a3fc4b46

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
import Theorems.hex_55.hex_36.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_C_0af26bf3b0e5
import Theorems.hex_a3.hex_af.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_chartPrimeB_710d15333908
import Theorems.hex_69.hex_89.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_chartPrimeB_isPrime_1c5510be6173
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']
namespace GroundTheory.Heights₂.Heights.VerticalPointChart
theorem _root_.solution (y : (Σ _ : Unit, T) → K') {t : T} {W : Ideal (MRing (fun _ : Unit => T))}
    (hB : Module.Finite ℤ (curveRing y))
    (hPW : mCoordIdeal y ≤ W) (hWp : W.IsPrime) (ht : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W)
    (hyt : y ⟨(), t⟩ ≠ 0) {n : ℤ} (hn : n ≠ 0) (hnW : (C n : MRing (fun _ : Unit => T)) ∈ W) :
    (chartPrimeB y t W hyt).IsMaximal := by
  have := chartPrimeB_isPrime y hPW hWp ht hyt
  have hnm : (n : curveRing y) ∈ chartPrimeB y t W hyt := by
    refine mem_chartPrimeB.mpr ⟨0, C n, form_C n, hnW, ?_⟩
    simp
  have : Module.Finite ℤ (curveRing y ⧸ chartPrimeB y t W hyt) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ (chartPrimeB y t W hyt)).toLinearMap
      Ideal.Quotient.mk_surjective
  have htor : Module.IsTorsion ℤ (curveRing y ⧸ chartPrimeB y t W hyt) := by
    intro x
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    show n • Ideal.Quotient.mk _ b = 0
    rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk (chartPrimeB y t W hyt)), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ hnm
  have : Finite (curveRing y ⧸ chartPrimeB y t W hyt) := Module.finite_of_fg_torsion _ htor
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
end GroundTheory.Heights₂.Heights.VerticalPointChart
