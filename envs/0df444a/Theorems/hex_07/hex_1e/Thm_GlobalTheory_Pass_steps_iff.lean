-- Prove2me | Theorems.hex_07.hex_1e.Thm_GlobalTheory_Pass_steps_iff
-- name    : GlobalTheory.Pass.steps_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:59:23.018132+00:00
-- url     : https://prove2.me/theorems/071ee836-42e1-4525-b9be-7d8b359904fb
-- title:
--   Pass: steps iff
-- statement:
--   The Pass construction uses the steps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/StepJumpDirect.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/StepJumpDirect.lean#L193-L194

import Definitions.hex_cf.hex_b0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceSingleEndomorphism
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pass
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct
open Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
variable {D : D7}

theorem GlobalTheory.Pass.steps_iff : Steps ↔ StepCut ∧ StepsNoCut := by sorry
