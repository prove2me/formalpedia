-- Prove2me | Theorems.hex_01.hex_36.Thm_GlobalTheory_T_localization_preserves_closedness
-- name    : GlobalTheory.T.localization_preserves_closedness
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:12.955578+00:00
-- url     : https://prove2.me/theorems/01367354-dc35-5d70-ad95-482e5cfe033f
-- title:
--   T: localization preserves closedness
-- statement:
--   The T construction uses the localization preserves closedness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosednessStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosednessStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9f.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosedness
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_e3.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosednessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_preserves_closedness : ∀ {S : Type} [CommRing S] (ϖ : S), (Val ϖ → Loc S ∧ Loc (Localization.Away ϖ)) ∧ (Aic S → Aic (Localization.Away ϖ)) := by sorry
