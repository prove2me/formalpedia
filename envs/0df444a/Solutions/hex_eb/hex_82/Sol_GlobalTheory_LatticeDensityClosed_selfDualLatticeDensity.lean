-- Prove2me | solution 1 for GlobalTheory.LatticeDensityClosed.selfDualLatticeDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:43.400444+00:00
-- url     : https://prove2.me/submissions/13aabe46-d144-41dd-8d0d-0fb98e2f3557

import Mathlib
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Definitions.hex_8a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticesUnramifiedPlaceNoHypothesis
import Definitions.hex_5a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeDensity
import Theorems.hex_64.hex_81.Thm_GlobalTheory_LatticeDensity_localDensity_of_selfDualLatticeLemmas
import Theorems.hex_22.hex_ec.Thm_GlobalTheory_LocalDensityCompare_localDensity_iff
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_UnramSelfDualClosed_selfDualLatticeLemmas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatticeDensityClosed
namespace GlobalTheory.LatticeDensityClosed
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.SelfDualLatticeDensity :=
  GlobalTheory.LocalDensityCompare.localDensity_iff.1
    (GlobalTheory.LatticeDensity.localDensity_of_selfDualLatticeLemmas
      GlobalTheory.UnramSelfDualClosed.selfDualLatticeLemmas)
end GlobalTheory.LatticeDensityClosed
