-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.redM_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:25:05.698812+00:00
-- url     : https://prove2.me/submissions/3404b455-65b4-44fa-ad83-fb72e6ac6995

import Mathlib
import Definitions.hex_04.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedKillsToSome
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullRetype
import Definitions.hex_33.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFirstChernThickeningMuBOfIsFirstChernDeRham
import Definitions.hex_25.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullSqLePullToSq
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_e5.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClsEqOfEq
import Definitions.hex_2e.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedMorCupOne
import Definitions.hex_4a.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedTrans
import Definitions.hex_14.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedMCup
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullUnitClass
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Theorems.hex_19.hex_27.Thm_GlobalTheory_CompanionTheory_RedCup_redM_cup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) (r : Option ℤ) (c : b.R) {i j k : ℕ} (h : i + j = k)
    (x : HO Q i) (y : HO Q j), redM Q r c k ((CH.mulP (sP Q).A).cup h x y) = (sqP (stdI Q r c)).cup h (redM Q r c i x) (redM Q r c j y) := @GlobalTheory.CompanionTheory.RedCup.redM_cup
end CrystallineSemistableComparison.Pb
