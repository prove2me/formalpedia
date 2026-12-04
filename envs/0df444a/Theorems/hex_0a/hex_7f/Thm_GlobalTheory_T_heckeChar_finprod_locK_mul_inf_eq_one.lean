-- Prove2me | Theorems.hex_0a.hex_7f.Thm_GlobalTheory_T_heckeChar_finprod_locK_mul_inf_eq_one
-- name    : GlobalTheory.T.heckeChar_finprod_locK_mul_inf_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:40:33.398508+00:00
-- url     : https://prove2.me/theorems/0a7f7661-e7d6-5ae1-8f48-91ac371e6335
-- title:
--   T: hecke Char finprod loc K mul inf eq one
-- statement:
--   The T construction uses the hecke Char finprod loc K mul inf eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharFinprodLocKMulInfEqOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharFinprodLocKMulInfEqOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharFinprodLocKMulInfEqOne
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharFinprodLocKMulInfEqOneStatement
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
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

theorem GlobalTheory.T.heckeChar_finprod_locK_mul_inf_eq_one : ∀ (E : Type) [Field E] [NumberField E] (χ : HChar E) (k : Eˣ), (Function.mulSupport fun w : Pl E => χ.locK w k).Finite ∧ (∏ᶠ w : Pl E, χ.locK w k) * χ.inf k = 1 := by sorry
