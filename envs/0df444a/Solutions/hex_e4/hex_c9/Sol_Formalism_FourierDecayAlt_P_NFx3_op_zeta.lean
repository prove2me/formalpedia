-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.op_zeta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T22:57:39.384024+00:00
-- url     : https://prove2.me/submissions/a1f6e3c6-5f43-41fb-92b4-9c2453cb32ba

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_c4.hex_2b.Thm_Formalism_FourierDecayAlt_P_NFx3_end_ext_dom
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL
import Theorems.hex_5b.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_open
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

theorem solution (X : ActualOps k r z z' π π') (Y : ℂ) (a b : Fin 2) (j : Fin 6) (s : ℂ)
    (hpt : ∀ (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r), (c, g) ∈ DomR k r z z' →
      tL k r z z' (Fin.last r) Y a b (fun x => fnVal k r z z' j x • (Φ : Fn k r (Wq →L[ℂ] Wp)) c x) g =
        fnVal k r z z' j g • tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g +
          s • tL k r z z' (Fin.last r) Y 1 1 ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g) :
    X.t Y a b * X.fn j = X.fn j * X.t Y a b + s • X.t Y 1 1 := by
--EXTRA--
  apply Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
  intro Φ c hc g hg
  have hD : (c, g) ∈ DomR k r z z' := ⟨hc, hg.1, hg.2⟩
  have hLL := Formalism.FourierDecayAlt.P.Qx2.ll_tL (E := Wq →L[ℂ] Wp) (i := Fin.last r)
    (Formalism.FourierDecayAlt.P.Qx8.Dp_open k r z z') z z' Y a b
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
  rw [X.t_apply _ _ _ _ _ hD, X.fn_apply _ _ _ hD, X.t_apply _ _ _ _ _ hD, X.t_apply _ _ _ _ _ hD]
  rw [hLL.loc _ (fun x => fnVal k r z z' j x • (Φ : Fn k r (Wq →L[ℂ] Wp)) c x)
    (fun y hy => X.fn_apply j Φ (c, y) ⟨hc, hy.1, hy.2⟩) g hg]
  exact hpt Φ c g hD

