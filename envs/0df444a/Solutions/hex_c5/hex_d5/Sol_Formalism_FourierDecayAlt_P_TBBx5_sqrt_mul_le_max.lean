-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.sqrt_mul_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:29.108084+00:00
-- url     : https://prove2.me/submissions/465a5a62-8425-4c24-ab9e-83dbfa7c4443

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) : Real.sqrt (a * b) ≤ max a b := by
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  calc Real.sqrt (a * b) ≤ Real.sqrt (max a b * max a b) :=
        Real.sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) _hb hm)
    _ = max a b := Real.sqrt_mul_self hm
end Formalism.FourierDecayAlt.P.TBBx5
