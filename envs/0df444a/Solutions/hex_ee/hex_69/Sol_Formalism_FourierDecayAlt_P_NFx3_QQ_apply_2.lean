-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.QQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T17:41:24.15439+00:00
-- url     : https://prove2.me/submissions/054c4e58-2f0d-4c8f-9fbb-f23a347146de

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
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

set_option maxHeartbeats 400000 in
theorem solution (X : ActualOps k r z z' π π') (Y : ℂ) (a b : Fin 2) :
    X.QQ Y a b = Q.mkP (X.t Y a b) (X.t (star Y) b a) := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [ActualOps, Q.mkP, X.QQ]; done)
  | (simp [ActualOps, Q.mkP, X.QQ] <;> ring)
  | (unfold ActualOps Q.mkP X.QQ <;> simp)
  | (simp only [ActualOps, Q.mkP, X.QQ] <;> rfl)
