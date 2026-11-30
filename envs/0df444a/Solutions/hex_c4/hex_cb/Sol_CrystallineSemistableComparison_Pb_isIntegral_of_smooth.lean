-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.isIntegral_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:59:22.926716+00:00
-- url     : https://prove2.me/submissions/6ef2aa92-29e7-4ec8-a880-191bbafda46a

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_bd.hex_1c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsEtaleAwayPf
import Definitions.hex_88.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsIntegralOfSmoothPf
import Definitions.hex_2e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordsOfEtaleBasicOpenStatement
import Definitions.hex_ba.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordDimEqRelativeDimStatement
import Definitions.hex_98.hex_2d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsCoordBasicOpen
import Theorems.hex_c4.hex_81.Thm_CrystallineSemistableComparison_Pb_isIntegral_of_smooth_pf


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
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [ConnectedSpace X] (n : ℕ) [SmoothOfRelativeDimension n q] : IsIntegral X :=
  isIntegral_of_smooth_pf q n
end CrystallineSemistableComparison.Pb
