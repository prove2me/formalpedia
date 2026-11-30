-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LatCplB_smul_def__af0f5f05a0b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:36.219745+00:00
-- url     : https://prove2.me/submissions/04797d5e-3ff3-4b83-a7f7-3b20018de138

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
namespace GlobalTheory.CompanionTheory.LatCplB
theorem _root_.solution (u : W) (x : A f ξ l M) : u • x = ofW f ξ l M u * x := rfl
end GlobalTheory.CompanionTheory.LatCplB
