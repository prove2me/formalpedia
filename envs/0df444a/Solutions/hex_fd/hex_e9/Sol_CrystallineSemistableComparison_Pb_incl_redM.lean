-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.incl_redM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:57.635015+00:00
-- url     : https://prove2.me/submissions/c5693197-120f-4ed9-8081-9ac8dcd92321

import Mathlib
import Definitions.hex_ab.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MuBNat
import Definitions.hex_a6.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullInclRedMor
import Definitions.hex_df.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DPullCEqZero
import Definitions.hex_30.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InclRedM
import Definitions.hex_e8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResKOne
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_ReductionChangeLevel
import Theorems.hex_6f.hex_8a.Thm_CrystallineSemistableComparison_Pb_incl_std
import Theorems.hex_65.hex_83.Thm_GlobalTheory_CompanionTheory_RedPull_incl_redM
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
theorem _root_.solution : ∀ {b : Base} {L : b.Fun} {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r : Option ℤ) (c : b.R) (j : ℕ) (z : HO Q j),
    ((incl h).sq (a := IdF.top _) (a' := IdF.top _) (fun _ _ _ => trivial) (incl_std h r c)).pull j (redM Q r c j z) =
      redM Q' r c j ((incl h).o.pull j z) := @GlobalTheory.CompanionTheory.RedPull.incl_redM
end CrystallineSemistableComparison.Pb
