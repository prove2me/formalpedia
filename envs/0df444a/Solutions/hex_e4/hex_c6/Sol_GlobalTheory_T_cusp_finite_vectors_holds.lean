-- Prove2me | solution 1 for GlobalTheory.T.cusp_finite_vectors_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:25:49.285841+00:00
-- url     : https://prove2.me/submissions/4c90afa8-7d90-4109-b02a-9ad48ec5d0b2

import Mathlib
import Definitions.hex_d3.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFiniteVectorsHolds
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_8c.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFiniteVectorsHoldsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_97.hex_48.Thm_GlobalTheory_CompanionTheory_Published_cuspFiniteVectorsGL
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CuspFiniteVectorsGL := by
  first | exact @GlobalTheory.CompanionTheory.Published.cuspFiniteVectorsGL | exact GlobalTheory.CompanionTheory.Published.cuspFiniteVectorsGL | (intros; apply GlobalTheory.CompanionTheory.Published.cuspFiniteVectorsGL <;> assumption)
end _root_.GlobalTheory.T
