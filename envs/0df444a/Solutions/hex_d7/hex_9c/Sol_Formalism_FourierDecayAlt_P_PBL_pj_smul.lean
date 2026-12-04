-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.pj_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:08:38.943723+00:00
-- url     : https://prove2.me/submissions/7351d7cb-088c-4f4a-ae0b-4496b8122cf9

import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_c2.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RatioBound
import Theorems.hex_59.hex_57.Thm_Formalism_FourierDecayAlt_P_PBL_pj_sl
import Theorems.hex_f5.hex_79.Thm_Formalism_FourierDecayAlt_P_PBL_pj_sr
import Theorems.hex_ce.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBL_pj_zero_l
import Theorems.hex_21.hex_74.Thm_Formalism_FourierDecayAlt_P_PBL_pj_zero_r
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_2a.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBL_nv_smul
import Theorems.hex_a5.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBL_nv_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
  (p : KB.Pl P Wp Wq) (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter) (ys : List ℝ) {ε : ℝ}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (x : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
    (y : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) (c d : ℂ)
    (hx : NV (p.T.bs j) ε x) (hy : NV (p.T.bs j) ε y) :
    KB.pairJ (p.form j hj w) ys (c • x) (d • y) = c * conj d * KB.pairJ (p.form j hj w) ys x y := by
  have h1 := pj_sl p j hj w ys 0 x (d • y) c nv_zero hx (nv_smul d hy)
  have h2 := pj_sr p j hj w ys x 0 y d hx nv_zero hy
  rw [zero_add, pj_zero_l p j hj w ys _ (nv_smul d hy), zero_add] at h1
  rw [zero_add, pj_zero_r p j hj w ys x hx, zero_add] at h2
  rw [h1, h2]; ring
end Formalism.FourierDecayAlt.P.PBL
