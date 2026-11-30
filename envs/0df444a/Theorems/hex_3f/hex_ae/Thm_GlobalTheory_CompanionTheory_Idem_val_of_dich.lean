-- Prove2me | Theorems.hex_3f.hex_ae.Thm_GlobalTheory_CompanionTheory_Idem_val_of_dich
-- name    : GlobalTheory.CompanionTheory.Idem.val_of_dich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:16.137136+00:00
-- url     : https://prove2.me/theorems/3fae3fc0-9eba-5365-8e97-54b16b99f345
-- title:
--   Idem: val of dich
-- statement:
--   The Idem construction uses the val of dich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationOfLocalDichotomy.lean#L10-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationOfLocalDichotomy.lean#L10-L83

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_19.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalInduction
import Definitions.hex_d2.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIff
import Definitions.hex_68.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationOfLocalDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Idem

theorem GlobalTheory.CompanionTheory.Idem.val_of_dich : ∀ {S : Type} [CommRing S] (ϖ : S),
    (∀ m : Ideal S, m.IsMaximal → Dich (Ideal.Quotient.mk (compI m) ϖ)) → Val ϖ := by sorry
