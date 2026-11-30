-- Prove2me | Theorems.hex_3a.hex_54.Thm_GlobalTheory_T_idempotent_localization_dichotomy
-- name    : GlobalTheory.T.idempotent_localization_dichotomy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:59.320881+00:00
-- url     : https://prove2.me/theorems/3a544232-7644-5dae-9dce-2246ec08f5b8
-- title:
--   T: idempotent localization dichotomy
-- statement:
--   The T construction uses the idempotent localization dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationDichotomyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationDichotomyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_01.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationDichotomy
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_c7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationDichotomyStatement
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

theorem GlobalTheory.T.idempotent_localization_dichotomy : ∀ {S : Type} [CommRing S] (ϖ : S) (P : Ideal S), P.IsPrime → (Val ϖ → Dich (Ideal.Quotient.mk (compI P) ϖ)) ∧ (ϖ ∈ nonZeroDivisors S → Ideal.Quotient.mk (compI P) ϖ ∈ nonZeroDivisors (S ⧸ compI P)) := by sorry
