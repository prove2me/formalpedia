-- Prove2me | Theorems.hex_08.hex_1b.Thm_Formalism_MainNotions_ElementDenominator_len_ne_top
-- name    : Formalism.MainNotions.ElementDenominator.len_ne_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:32.564434+00:00
-- url     : https://prove2.me/theorems/081beb50-281d-5a6a-9d07-d9a0fc963efb
-- title:
--   Element Denominator: len ne top
-- statement:
--   The Element Denominator construction uses the len ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LiftingTheoremOfExplicit.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LiftingTheoremOfExplicit.lean#L103-L107

import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_57.hex_4a.Def_Formalism_PadicSubsetSums_StableGradedCounts_DividedPowerCoeffValuation
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_ce.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheoremOfExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ElementDenominator
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module

theorem Formalism.MainNotions.ElementDenominator.len_ne_top {O : Type} [CommRing O] [IsDedekindDomain O] (x : O) (h : x ≠ 0) :
    Module.length O (O ⧸ Ideal.span {x}) ≠ ⊤ := by sorry
