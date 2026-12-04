-- Prove2me | solution 1 for GlobalTheory.FixLev.one_entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:15:29.733223+00:00
-- url     : https://prove2.me/submissions/53a1a4ed-5d88-49f9-9a8d-684514aa5b36

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointCutToFibreUnionStatement
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpenNhdOneOfIntegralEqOneOnFinsetStatement
import Definitions.hex_9b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfFixedVectorsAdelicLevelNeBotOfLocalLevel
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FixLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.FixLev
theorem _root_.solution (v : Pl E) (i j : Fin n) : (1 : GLw n v) i j ∈ v.adicCompletionIntegers E := by
  change (1 : Matrix (Fin n) (Fin n) (v.adicCompletion E)) i j ∈ _
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
end GlobalTheory.FixLev
