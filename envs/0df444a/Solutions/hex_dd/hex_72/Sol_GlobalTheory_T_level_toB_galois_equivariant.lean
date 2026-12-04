-- Prove2me | solution 1 for GlobalTheory.T.level_toB_galois_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:37.364674+00:00
-- url     : https://prove2.me/submissions/6d92b1a3-6aa2-425a-a947-5d5ef59792c8

import Mathlib
import Definitions.hex_6b.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBGaloisEquivariant
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_17.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBGaloisEquivariantStatement
import Theorems.hex_2f.hex_ae.Thm_GlobalTheory_CompanionTheory_LatC_sigmaB_toB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ (g : K.fixingSubgroup) (x y : (per l K).P), (per l K).σ g x = y → (lev h k).σB g ((lev h k).toB x) = (lev h k).toB y := by
  first | exact @GlobalTheory.CompanionTheory.LatC.sigmaB_toB | exact GlobalTheory.CompanionTheory.LatC.sigmaB_toB | (intros; apply GlobalTheory.CompanionTheory.LatC.sigmaB_toB <;> assumption)
end _root_.GlobalTheory.T
