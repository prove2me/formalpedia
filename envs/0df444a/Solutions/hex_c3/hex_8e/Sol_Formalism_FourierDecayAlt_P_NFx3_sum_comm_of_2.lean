-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.sum_comm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:06.239879+00:00
-- url     : https://prove2.me/submissions/638a8557-147c-46ba-9c01-800d04713b35

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (Pj : ι → Module.End ℂ V) (f : ι → ℂ) {A : Module.End ℂ V} (h : ∀ i, Commute (Pj i) A) :
    Commute (∑ i, f i • Pj i) A := by
  exact Commute.sum_left _ _ _ fun i _ => (h i).smul_left (f i)
end Formalism.FourierDecayAlt.P.NFx3
