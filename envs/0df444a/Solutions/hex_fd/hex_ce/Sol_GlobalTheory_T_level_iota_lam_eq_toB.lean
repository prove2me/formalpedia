-- Prove2me | solution 1 for GlobalTheory.T.level_iota_lam_eq_toB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:52:12.940662+00:00
-- url     : https://prove2.me/submissions/31d8c77f-c6c0-48ca-b026-04260b9c1693

import Mathlib
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToB
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_12.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToBStatement
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_CompanionTheory_LatC_iota_lam_eq_toB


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ (c : (per l K).A) (y : (per l K).P), (y : (per l K).B) = (per l K).i c → (lev h k).ι ((lev h k).lam c) = (lev h k).toB y := by
  first | exact @GlobalTheory.CompanionTheory.LatC.iota_lam_eq_toB | exact GlobalTheory.CompanionTheory.LatC.iota_lam_eq_toB | (intros; apply GlobalTheory.CompanionTheory.LatC.iota_lam_eq_toB <;> assumption)
end _root_.GlobalTheory.T
