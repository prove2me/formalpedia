-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.count1_pf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:35.358924+00:00
-- url     : https://prove2.me/submissions/b58c6aa2-0dd4-47f6-8d92-6577c9bdb706

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCount
import Definitions.hex_03.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_Count1Pf
import Theorems.hex_2c.hex_00.Thm_CompanionTheory_Rg_BcB_G3_count1_pf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
theorem _root_.solution (h1 : Param) : Count1 := by
  first
  | exact (CompanionTheory.Rg.BcB.G3.count1_pf h1)
  | (intros; exact (CompanionTheory.Rg.BcB.G3.count1_pf h1))
  | (apply CompanionTheory.Rg.BcB.G3.count1_pf <;> first | assumption | infer_instance)
