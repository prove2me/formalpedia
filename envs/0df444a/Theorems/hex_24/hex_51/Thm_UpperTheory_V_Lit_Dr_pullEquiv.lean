-- Prove2me | Theorems.hex_24.hex_51.Thm_UpperTheory_V_Lit_Dr_pullEquiv
-- name    : UpperTheory.V.Lit.Dr.pullEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:31:05.181723+00:00
-- url     : https://prove2.me/theorems/2451046f-3d5d-5891-b7f6-a2952deb7d0e
-- title:
--   Dr: pull Equiv
-- statement:
--   The Dr construction uses the pull Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/PullEquiv.lean#L10-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/PullEquiv.lean#L10-L43

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_9f.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_PullEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr

theorem UpperTheory.V.Lit.Dr.pullEquiv : PullEquiv := by sorry
