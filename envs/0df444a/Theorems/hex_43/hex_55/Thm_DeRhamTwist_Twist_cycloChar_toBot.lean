-- Prove2me | Theorems.hex_43.hex_55.Thm_DeRhamTwist_Twist_cycloChar_toBot
-- name    : DeRhamTwist.Twist.cycloChar_toBot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:56:43.279535+00:00
-- url     : https://prove2.me/theorems/43556644-6a4c-5725-b7d3-40975fccc47d
-- title:
--   Twist: cyclo Char to Bot
-- statement:
--   The Twist construction uses the cyclo Char to Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeRhamPotentiallySemistable/DeRhamTwists/ContinuousCyclotomicCharacter.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DeRhamPotentiallySemistable/DeRhamTwists/ContinuousCyclotomicCharacter.lean#L18-L19

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DeRhamTwist DeRhamTwist.Twist
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst
variable {l : ℕ} [Fact l.Prime]

theorem DeRhamTwist.Twist.cycloChar_toBot (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) :
    cycloChar ⊥ (toBot g) = chi0 l g := by sorry
