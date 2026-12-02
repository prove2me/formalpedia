-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.sum_comm_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:48:24.455807+00:00
-- url     : https://prove2.me/submissions/19339c0d-ee63-4b23-b557-68321ab64f8e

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

theorem solution (Pj : ι → Module.End ℂ V) (f : ι → ℂ) {A : Module.End ℂ V} (h : ∀ i, Commute (Pj i) A) :
    Commute (∑ i, f i • Pj i) A := by
--EXTRA--
  exact Commute.sum_left _ _ _ fun i _ => (h i).smul_left (f i)

