-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.uniformTheoremB_of_local_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:52:14.562463+00:00
-- url     : https://prove2.me/submissions/de80335b-97b6-4dc5-83da-aa61040647dd

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Theorems.hex_5e.hex_f6.Thm_Formalism_L2_SG_Pf_BesselExpansion_besselLocal_of_frame
import Theorems.hex_a9.hex_3e.Thm_Formalism_L2_SG_Pf_BesselExpansion_uniformTheoremB_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution (h : BesselExpansionLocalFrame) : WeightedBoundRotatedUniform := uniformTheoremB_of_local (besselLocal_of_frame h)
end Formalism.L2.SG.Pf.BesselExpansion
