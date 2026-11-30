-- Prove2me | Theorems.hex_22.hex_e4.Thm_GlobalTheory_CompanionTheory_LatCpl_dvd_of_mem
-- name    : GlobalTheory.CompanionTheory.LatCpl.dvd_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:48:17.721859+00:00
-- url     : https://prove2.me/theorems/22e42544-ec5d-545d-8c85-39aad4d08640
-- title:
--   Lat Cpl: dvd of mem
-- statement:
--   The Lat Cpl construction uses the dvd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L208-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L208-L214

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l}

theorem GlobalTheory.CompanionTheory.LatCpl.dvd_of_mem {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i < m) {w : W}
    (hw : f w * dpE f ξ l M i ∈ Ideal.span {f ξ ^ (i + 1)}) : ξ ∣ w := by sorry
