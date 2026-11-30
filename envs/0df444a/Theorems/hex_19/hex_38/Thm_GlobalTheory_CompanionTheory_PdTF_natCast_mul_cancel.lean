-- Prove2me | Theorems.hex_19.hex_38.Thm_GlobalTheory_CompanionTheory_PdTF_natCast_mul_cancel
-- name    : GlobalTheory.CompanionTheory.PdTF.natCast_mul_cancel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:24:41.475903+00:00
-- url     : https://prove2.me/theorems/1938943f-2970-5cbd-924e-b2efc869f9fa
-- title:
--   Pd TF: nat Cast mul cancel
-- statement:
--   The Pd TF construction uses the nat Cast mul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerStructureExists.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerStructureExists.lean#L8-L12

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_de.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerStructureExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PdTF

theorem GlobalTheory.CompanionTheory.PdTF.natCast_mul_cancel {S : Type} [CommRing S] (hS : TF S) {n : ℕ} (hn : n ≠ 0) {a b : S}
    (e : (n : S) * a = (n : S) * b) : a = b := by sorry
