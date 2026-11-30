-- Prove2me | Theorems.hex_33.hex_d4.Thm_GlobalTheory_CompanionTheory_PadicShift_eq_of_shift_invariant
-- name    : GlobalTheory.CompanionTheory.PadicShift.eq_of_shift_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:02.012729+00:00
-- url     : https://prove2.me/theorems/33d4c019-7a64-5b31-92f0-b688727b6bf2
-- title:
--   Padic Shift: eq of shift invariant
-- statement:
--   The Padic Shift construction uses the eq of shift invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantToZModPow.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantToZModPow.lean#L90-L98

import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_3e.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Per
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PadicShift

theorem GlobalTheory.CompanionTheory.PadicShift.eq_of_shift_invariant (p : ℕ) [Fact p.Prime] {N : Type} (f : ℤ_[p] → N)
    (hf : IsLocallyConstant f) (h : ∀ z, f (z + 1) = f z) (z : ℤ_[p]) : f z = f 0 := by sorry
