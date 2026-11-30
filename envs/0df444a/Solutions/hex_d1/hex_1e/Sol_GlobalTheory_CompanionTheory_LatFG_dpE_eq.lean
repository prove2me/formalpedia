-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatFG.dpE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:57:25.382015+00:00
-- url     : https://prove2.me/submissions/b588adaa-f786-4aed-947d-fa4d74e42846

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_56.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPowStatement
import Definitions.hex_49.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationFg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatFG
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
namespace GlobalTheory.CompanionTheory.LatFG
theorem _root_.solution (i : ℕ) : Lat.dpE f ξ l M i =
    (((i.factorial : ℚ))⁻¹ * (((l : ℚ) ^ M)⁻¹) ^ i) • f ξ ^ i := by
  simp only [Lat.dpE, Lat.η, smul_pow, mul_smul]
end GlobalTheory.CompanionTheory.LatFG
