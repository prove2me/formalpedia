-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.unipotent_haar_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T21:30:08.978067+00:00
-- url     : https://prove2.me/submissions/2862ee9d-c3b4-4c2f-8f9b-842b5bbaf696

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Theorems.hex_1d.hex_d5.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_base_case
import Theorems.hex_5c.hex_04.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_of_parts
import Theorems.hex_7b.hex_f1.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_recursion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.B2x6
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.B2.HaarNExists :=
  unipotent_haar_of_parts unipotent_haar_recursion unipotent_haar_base_case
end Formalism.FourierDecayAlt.P
