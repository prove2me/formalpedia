-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.mIClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:29:27.487265+00:00
-- url     : https://prove2.me/submissions/2ad5af5f-9e0b-4ec5-9cfb-90805132e9a5

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Theorems.hex_04.hex_01.Thm_Formalism_MainNotions_Gaps_MI_std_class
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution : MIClass := by
  intro K H k
  letI := H.cmStar
  haveI := H.isCMField_hostE
  exact std_class H.E (fun φ a => NumberField.IsCMField.complexEmbedding_complexConj H.E φ a) k
end Formalism.MainNotions.Gaps.MI
