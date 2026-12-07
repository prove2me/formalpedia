-- Prove2me | solution 1 for GlobalTheory.T.absHalf_conjugatePlace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:21.74859+00:00
-- url     : https://prove2.me/submissions/5f5b954e-6f3a-48c3-bfbc-f0778e43c656

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfConjugatePlaceEq
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_11.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfConjugatePlaceEqStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_cb.hex_9b.Thm_GlobalTheory_BCT_AbsHalfConj_absHalf_conjPl
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w u : Pl E), u ≠ w → u.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) → ∀ x : E, absHalf u (algebraMap E (u.adicCompletion E) x) = absHalf w (algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x)) := by
  first | exact @GlobalTheory.BCT.AbsHalfConj.absHalf_conjPl | exact GlobalTheory.BCT.AbsHalfConj.absHalf_conjPl | (intros; apply GlobalTheory.BCT.AbsHalfConj.absHalf_conjPl <;> assumption)
end _root_.GlobalTheory.T
