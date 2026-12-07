-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.ClsEqP.A_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:20.221183+00:00
-- url     : https://prove2.me/submissions/431412cd-5612-4bff-9ee4-f48566d339e5

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_9e.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_9f.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsEq
import Theorems.hex_33.hex_e2.Thm_PositivityTheory_Rg_BcB_G3_ClsEqP_psi_C
import Theorems.hex_3c.hex_72.Thm_PositivityTheory_Rg_BcB_G3_ClsEqP_psi_Q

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.ClsEqP
variable {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]
namespace PositivityTheory.Rg.BcB.G3.ClsEqP
theorem _root_.solution (ρ : B →+* Matrix (Fin n) (Fin n) k) (s : k) (u v a : B) :
    (ρ u - s • ρ v) * ρ a = ρ a * (ρ u - s • ρ v) := by
  rw [← psi_Q, ← psi_C ρ s a, ← map_mul, ← map_mul, mul_comm]
end PositivityTheory.Rg.BcB.G3.ClsEqP
