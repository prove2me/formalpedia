-- Prove2me | Theorems.hex_27.hex_9f.Thm_GlobalTheory_CompanionTheory_QPd_not_dvd_choose
-- name    : GlobalTheory.CompanionTheory.QPd.not_dvd_choose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:41.696578+00:00
-- url     : https://prove2.me/theorems/279fae4e-5896-5cf3-abaf-d338f19f89d6
-- title:
--   QPd: not dvd choose
-- statement:
--   The QPd construction uses the not dvd choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclotomicDividedPowerExpansion.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CyclotomicDividedPowerExpansion.lean#L42-L57

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_15.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclotomicDividedPowerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QPd

theorem GlobalTheory.CompanionTheory.QPd.not_dvd_choose {p : ℕ} (hp : p.Prime) (a c : ℕ) (hc : c < p) :
    ¬ p ∣ (a * p + c).choose c := by sorry
