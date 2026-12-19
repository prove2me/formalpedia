-- Prove2me | solution 2 for CrystallineSemistableComparison.Pb.gr_cech_fin_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:34:31.409373+00:00
-- url     : https://prove2.me/submissions/67aad275-80fe-4305-b21d-569290cd3547

import Mathlib
import Definitions.hex_44.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreStH
import Definitions.hex_d2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCechCohomologyFiniteStatement
import Definitions.hex_f9.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_cech_fin
import Theorems.hex_2a.hex_f6.Thm_CrystallineSemistableComparison_Pb_globSerreSt_h
import Theorems.hex_a5.hex_a7.Thm_CrystallineSemistableComparison_Pb_globVanSt_h
import Theorems.hex_3a.hex_80.Thm_CrystallineSemistableComparison_Pb_locGr_h
import Theorems.hex_37.hex_2d.Thm_CrystallineSemistableComparison_Pb_polyTf_h
import Theorems.hex_e5.hex_88.Thm_GlobalTheory_T_graded_cech_cohomology_finite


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
set_option maxHeartbeats 4000000
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : KH.GrCechFin :=
  @GlobalTheory.T.graded_cech_cohomology_finite locGr_h polyTf_h globSerreSt_h globVanSt_h
end CrystallineSemistableComparison.Pb
