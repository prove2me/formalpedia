-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.degree_of_plane_wave
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:10:40.892734+00:00
-- url     : https://prove2.me/submissions/c7a77dfc-accf-4a3f-9282-26ef8b5053ec

import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Theorems.hex_f7.hex_59.Thm_Formalism_FourierDecayAlt_P_PBG_slicePolyAll
import Theorems.hex_1c.hex_13.Thm_Formalism_FourierDecayAlt_P_PBG_degWave_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.PBG
namespace _root_.Formalism.FourierDecayAlt.P
theorem _root_.solution : KB.DegWave := degWave_of slicePolyAll
end _root_.Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P.PBG
