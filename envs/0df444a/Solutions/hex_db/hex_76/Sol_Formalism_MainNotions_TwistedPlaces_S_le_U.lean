-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.S_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:52:54.678294+00:00
-- url     : https://prove2.me/submissions/19ddb9b7-7ef1-41a0-8db1-29c8c2cbbd32

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d4.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_five


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : L.Sc ≤ 4 * Ub L C := by
  have hS := L.Sc_eq
  have hSp := L.Sc_pos
  have hk : (0 : ℝ) < D.R.k := by linarith [k_ge_five D]
  have hDel : 0 < (D.s.Del : ℝ) := by
    by_contra h; push_neg at h
    have : L.Sc ≤ 0 := by rw [hS]; nlinarith
    linarith
  have h := P.logDel
  have hxe : 0 ≤ L.sc.x ^ (L.sc.eps / 4) := Real.rpow_nonneg (x_pos L).le _
  have hD : (D.s.Del : ℝ) ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := by
    rw [← Real.exp_log hDel]; exact Real.exp_le_exp.2 (by linarith)
  have hkx : (D.R.k : ℝ) ≤ L.sc.x ^ C := hPar.2.2.1
  rw [hS]
  unfold Ub
  have h1 : L.sc.x ^ C ≤ L.sc.x ^ (C + 2) := Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le (by linarith)
  have : (D.R.k : ℝ) * (D.s.Del : ℝ) ≤ L.sc.x ^ (C + 2) * Real.exp (L.sc.x ^ (L.sc.eps / 4)) :=
    mul_le_mul (hkx.trans h1) hD hDel.le (Real.rpow_nonneg (x_pos L).le _)
  linarith
end Formalism.MainNotions.TwistedPlaces
