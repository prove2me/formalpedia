-- Prove2me | solution 1 for LateralTheory.E.LineChartPf.LineChart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:12:16.973033+00:00
-- url     : https://prove2.me/submissions/b5e209ea-b35f-45de-ab64-0548561662d4

import Definitions.hex_10.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding_EmbedOfLines
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c0.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LineChartPf
import Theorems.hex_41.hex_bf.Thm_LateralTheory_E_LineChartPf_tensor_C
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.LineChartPf
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.E.LineChartPf
theorem _root_.solution : LateralTheory.E.EmbedPf.LineChart := by
  intro L S l hl R _ j0 hj0
  obtain ⟨_, f, hsq⟩ := hl
  let m := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))))
    (terminal.from S) (terminal.from P1) j0 projectiveLineAffineChartOverIntegers zIso.hom
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let E := (polyEquivTensor ℤ R).toRingEquiv.toCommRingCatIso
  refine ⟨Spec.map E.inv ≫ (pullbackSpecIso ℤ R (Polynomial ℤ)).inv ≫ m ≫ hsq.flip.isoPullback.inv,
    inferInstance, ?_⟩
  simp only [Category.assoc, IsPullback.isoPullback_inv_fst, m, pullback.lift_fst,
    pullbackSpecIso_inv_fst_assoc]
  have key : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (A := R) (B := Polynomial ℤ)) ≫ E.inv =
      CommRingCat.ofHom Polynomial.C := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact tensor_C R a
  rw [← Spec.map_comp_assoc, key]
end LateralTheory.E.LineChartPf
