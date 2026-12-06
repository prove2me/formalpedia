-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.gr_aff_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:23:25.646967+00:00
-- url     : https://prove2.me/submissions/92f6662f-7f20-4aae-90ea-4ebefdf0d488

import Mathlib
import Definitions.hex_44.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreStH
import Definitions.hex_77.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineGradedCohomologyVanishingStatement
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Theorems.hex_2a.hex_f6.Thm_CrystallineSemistableComparison_Pb_globSerreSt_h
import Theorems.hex_a5.hex_a7.Thm_CrystallineSemistableComparison_Pb_globVanSt_h
import Theorems.hex_3a.hex_80.Thm_CrystallineSemistableComparison_Pb_locGr_h
import Theorems.hex_ed.hex_a9.Thm_CrystallineSemistableComparison_Pb_locVan_h
import Theorems.hex_37.hex_2d.Thm_CrystallineSemistableComparison_Pb_polyTf_h
import Theorems.hex_c5.hex_a4.Thm_GlobalTheory_T_affine_graded_cohomology_vanishing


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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : KH.GrAff :=
  GlobalTheory.T.affine_graded_cohomology_vanishing locGr_h locVan_h polyTf_h globSerreSt_h globVanSt_h
end CrystallineSemistableComparison.Pb
