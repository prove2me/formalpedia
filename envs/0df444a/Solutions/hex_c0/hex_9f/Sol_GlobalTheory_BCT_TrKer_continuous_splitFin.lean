-- Prove2me | solution 1 for GlobalTheory.BCT.TrKer.continuous_splitFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:51.186012+00:00
-- url     : https://prove2.me/submissions/9ba4e445-0eb0-4048-8f8e-75136d429ad3

import Mathlib
import Definitions.hex_c6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWsp
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_50.hex_80.Thm_GlobalTheory_UnitarySplit_dense_and_split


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
namespace GlobalTheory.BCT.TrKer
theorem _root_.solution : Continuous (splitFin E n) :=
  (GlobalTheory.UnitarySplit.dense_and_split E n).2.2.2.choose_spec.choose_spec.1
end GlobalTheory.BCT.TrKer
