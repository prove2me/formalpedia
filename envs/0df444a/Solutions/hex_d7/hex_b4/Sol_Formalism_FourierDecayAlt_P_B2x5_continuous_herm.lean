-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B2x5.continuous_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T14:46:35.456164+00:00
-- url     : https://prove2.me/submissions/2f9b485d-29f4-4208-8cd9-49e65294f6d0

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace Formalism.FourierDecayAlt.P.B2x5
theorem _root_.solution {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) :
    Continuous fun p : (ι → ℂ) × (ι → ℂ) => herm H p.1 p.2 := by
  simp only [herm, dotProduct, mulVec, Pi.star_apply]
  fun_prop
end Formalism.FourierDecayAlt.P.B2x5
