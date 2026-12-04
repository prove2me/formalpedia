-- Prove2me | solution 1 for Formalism.IndefR.Eqv.unimodGA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:03.812144+00:00
-- url     : https://prove2.me/submissions/44b42868-5f39-4998-a065-d7448efcdec1

import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_e2.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_UnimodP
import Definitions.hex_ac.hex_d7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJUnimod
import Definitions.hex_25.hex_12.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AdUnimod
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Theorems.hex_e2.hex_5a.Thm_Formalism_IndefR_Eqv_unimodGA_of_frames
import Theorems.hex_c7.hex_8f.Thm_Formalism_IndefR_Eqv_UI_frames_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Eqv
theorem _root_.solution {D : D7} (V : HSp D) : UnimodGA V :=
  unimodGA_of_frames (UI.frames_nonempty D V).some
end Formalism.IndefR.Eqv
