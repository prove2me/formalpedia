-- Prove2me | solution 2 for P2M_Formalism_FourierDecayAlt_P_CutSE_continuous_hsVec__7ee32ccce039
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:47.410145+00:00
-- url     : https://prove2.me/submissions/8fe66b52-3cec-4983-86f8-2836cfccf2a7

import Mathlib
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution : Continuous (fun A : Wq →L[ℂ] Wp => B.hsVec A) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold B.hsVec; first | fun_prop | continuity | measurability | simp_all | aesop)
