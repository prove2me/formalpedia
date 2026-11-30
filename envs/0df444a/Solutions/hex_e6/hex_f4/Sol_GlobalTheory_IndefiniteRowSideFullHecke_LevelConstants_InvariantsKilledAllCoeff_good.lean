-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.InvariantsKilledAllCoeff.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:17:25.328296+00:00
-- url     : https://prove2.me/submissions/131c2b96-a38a-4a15-97f6-6edfbc556696

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
namespace InvariantsKilledAllCoeff
theorem _root_.solution {D : D7} (h : InvariantsKilledAllCoeff D) :
    InvariantsKilled D :=
  fun l _ K s LL hg => h l K s LL hg.1 hg.2.1 hg.2.2.1
end InvariantsKilledAllCoeff
end GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants
