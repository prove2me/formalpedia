-- Prove2me | Theorems.hex_12.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_LatCplB___smul_2469e74be478
-- name    : P2M_GlobalTheory_CompanionTheory_LatCplB___smul_2469e74be478
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:43.662522+00:00
-- url     : https://prove2.me/theorems/12aeeb98-cbe7-5c03-8bb5-69ca2d78f32e
-- title:
--   P2 M Global Theory Companion Theory Lat Cpl B   smul 2469e74be478: P2 M Global Theory Companion Theory Lat Cpl B   smul 2469e74be478
-- statement:
--   The P2 M Global Theory Companion Theory Lat Cpl B   smul 2469e74be478 construction uses the P2 M Global Theory Companion Theory Lat Cpl B   smul 2469e74be478 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicCompleteL.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicCompleteL.lean#L31-L32

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_04.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicCompleteL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCplB
open Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_LatCplB___smul_2469e74be478 (u : W) (x : A f ξ l M) : ι f ξ l M (u • x) = f u * ι f ξ l M x := by sorry

alias «GlobalTheory».«CompanionTheory».«LatCplB».«ι_smul» := P2M_GlobalTheory_CompanionTheory_LatCplB___smul_2469e74be478
