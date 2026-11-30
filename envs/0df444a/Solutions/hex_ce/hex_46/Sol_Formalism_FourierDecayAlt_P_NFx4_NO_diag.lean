-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:02:58.12381+00:00
-- url     : https://prove2.me/submissions/67afc495-a328-411d-9c9a-197032250d1d

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {R : Type} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [NoZeroSMulDivisors ℂ R]
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution {c : ℂ} (hc : c ≠ 0) {Pp T T22 W U G L Gi : R} (hE : Pp * T * Pp = c • (G * L * Pp))
    (h22 : Pp * T22 * Pp = c • (G * Pp)) (hcomm : T * W = W * T + U * T22) (hPW : Pp * W = W * Pp)
    (hPU : Pp * U = U * Pp) (hGW : G * W = W * G) (hGU : G * U = U * G) (hGi : Gi * G = 1) :
    (L * W - W * L) * Pp = U * Pp := by
  have e0 : Pp * T * Pp * W = W * (Pp * T * Pp) + U * (Pp * T22 * Pp) := by
    calc Pp * T * Pp * W = Pp * (T * W) * Pp := by rw [mul_assoc (Pp * T), hPW]; simp only [mul_assoc]
      _ = Pp * (W * T + U * T22) * Pp := by rw [hcomm]
      _ = (Pp * W) * T * Pp + (Pp * U) * T22 * Pp := by simp only [mul_add, add_mul, mul_assoc]
      _ = W * (Pp * T * Pp) + U * (Pp * T22 * Pp) := by rw [hPW, hPU]; simp only [mul_assoc]
  have e1 : c • (G * L * Pp * W) = c • (W * (G * L * Pp) + U * (G * Pp)) := by
    rw [hE, h22, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← smul_add] at e0
    exact e0
  have e2 := smul_right_injective R hc e1
  have e3 : G * ((L * W - W * L) * Pp) = G * (U * Pp) := by
    calc G * ((L * W - W * L) * Pp) = G * L * Pp * W - W * (G * L * Pp) := by
          simp only [sub_mul, mul_sub, mul_assoc]
          rw [hPW, ← mul_assoc W G, ← hGW]
          simp only [mul_assoc]
      _ = U * (G * Pp) := by rw [e2]; abel
      _ = G * (U * Pp) := by rw [← mul_assoc, ← hGU, mul_assoc]
  calc (L * W - W * L) * Pp = Gi * G * ((L * W - W * L) * Pp) := by rw [hGi, one_mul]
    _ = Gi * G * (U * Pp) := by rw [mul_assoc, e3, ← mul_assoc]
    _ = U * Pp := by rw [hGi, one_mul]
end Formalism.FourierDecayAlt.P.NFx4.NO
