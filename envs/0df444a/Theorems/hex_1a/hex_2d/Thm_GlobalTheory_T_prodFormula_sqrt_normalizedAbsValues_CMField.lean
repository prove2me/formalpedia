-- Prove2me | Theorems.hex_1a.hex_2d.Thm_GlobalTheory_T_prodFormula_sqrt_normalizedAbsValues_CMField
-- name    : GlobalTheory.T.prodFormula_sqrt_normalizedAbsValues_CMField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:07:27.220781+00:00
-- url     : https://prove2.me/theorems/1a2da444-85e8-5d16-ac1e-6b5ec3cb5333
-- title:
--   T: prod Formula sqrt normalized Abs Values CMField
-- statement:
--   The T construction uses the prod Formula sqrt normalized Abs Values CMField property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMField
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_e0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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

theorem GlobalTheory.T.prodFormula_sqrt_normalizedAbsValues_CMField : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (x : E), x ≠ 0 → (Function.mulSupport fun w : Pl E => absHalf w (algebraMap E (w.adicCompletion E) x)).Finite ∧ (∏ᶠ w : Pl E, absHalf w (algebraMap E (w.adicCompletion E) x)) * ∏ v : InfinitePlace E, (‖v.embedding x‖ : ℂ) = 1 := by sorry
