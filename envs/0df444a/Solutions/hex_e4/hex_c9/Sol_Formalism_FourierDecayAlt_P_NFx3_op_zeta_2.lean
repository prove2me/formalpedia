-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.op_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:04:08.439717+00:00
-- url     : https://prove2.me/submissions/a329b52f-dcd5-4505-ad17-85d397e0f786

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_81.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx5_end_ext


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
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (X : ActualOps k r z z' π π') (Y : ℂ) (a b : Fin 2) (j : Fin 6) (s : ℂ)
    (hpt : ∀ (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r), (c, g) ∈ DomR k r z z' →
      tL k r z z' (Fin.last r) Y a b (fun x => fnVal k r z z' j x • (Φ : Fn k r (Wq →L[ℂ] Wp)) c x) g =
        fnVal k r z z' j g • tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g +
          s • tL k r z z' (Fin.last r) Y 1 1 ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g) :
    X.t Y a b * X.fn j = X.fn j * X.t Y a b + s • X.t Y 1 1 := by
  refine APL.end_ext fun Φ => ?_
  funext c g
  show ((X.t Y a b (X.fn j Φ) : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
    ((X.fn j (X.t Y a b Φ) : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g +
      s • ((X.t Y 1 1 Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g
  by_cases hx : (c, g) ∈ DomR k r z z'
  · have e1 : ((X.t Y a b (X.fn j Φ) : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
        tL k r z z' (Fin.last r) Y a b (((X.fn j Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c) g :=
      X.t_apply Y a b _ (c, g) hx
    have e2 : ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
        tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g := X.t_apply Y a b Φ (c, g) hx
    have e3 : ((X.t Y 1 1 Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
        tL k r z z' (Fin.last r) Y 1 1 ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g := X.t_apply Y 1 1 Φ (c, g) hx
    rw [e1]
    simp only [APL.fn_coe]
    rw [e2, e3]
    exact hpt Φ c g hx
  · rw [(X.t Y a b (X.fn j Φ)).2.1 (c, g) hx, (X.fn j (X.t Y a b Φ)).2.1 (c, g) hx,
      (X.t Y 1 1 Φ).2.1 (c, g) hx, smul_zero, add_zero]
end Formalism.FourierDecayAlt.P.NFx3
