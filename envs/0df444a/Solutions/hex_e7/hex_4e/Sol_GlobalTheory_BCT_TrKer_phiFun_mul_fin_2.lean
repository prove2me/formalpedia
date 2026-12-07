-- Prove2me | solution 2 for GlobalTheory.BCT.TrKer.phiFun_mul_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:10:02.387435+00:00
-- url     : https://prove2.me/submissions/4ccf75ef-575c-44eb-a56f-d5b394529f9f

import Mathlib
import Definitions.hex_c6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWsp
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Theorems.hex_79.hex_8c.Thm_GlobalTheory_BCT_TrKer_phiFun_apply
import Theorems.hex_3b.hex_af.Thm_GlobalTheory_BCT_TrKer_splitFin_mul_fin
import Theorems.hex_53.hex_72.Thm_GlobalTheory_BCT_TrKer_wInf_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (lam : InfinitePlace E → DomWeight n) (F : finU E n → Module.Dual ℂ (Wsp lam)) (w : Wsp lam)
    (g : UA E n) (k : finU E n) :
    phiFun lam F w (g * k.1) = phiFun lam (rightReg ℂ (finU E n) (Module.Dual ℂ (Wsp lam)) k F) w g := by
  rw [phiFun_apply, phiFun_apply, splitFin_mul_fin, map_mul, wInf_fin, mul_one]
  rfl
