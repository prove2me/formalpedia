-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinPol.isClosed_KGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:52.614092+00:00
-- url     : https://prove2.me/submissions/f15399ce-b1f4-496d-9271-0137a6c569a0

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSectionStatement
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Theorems.hex_10.hex_89.Thm_GlobalTheory_BCT_ThBasic_twist_basic
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinPol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.FinPol
theorem _root_.solution (hU : Unr E) (n : ℕ) (w : Pl E) :
    IsClosed (GlobalTheory.LFun.KGL w n : Set (GLw n w)) :=
  (ThBasic.twist_basic E hU n w).2.2.2.2.2.1.isClosed
end GlobalTheory.CompanionTheory.FinPol
