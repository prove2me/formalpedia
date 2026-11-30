-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.log_qd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:52:48.759559+00:00
-- url     : https://prove2.me/submissions/d4d94d34-1843-4f49-ae7e-20d6a2ba8eb8

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_b_eq
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one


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
theorem _root_.solution : Real.log D.host.q ≤ large₂ L ∧ Real.log D.host.d ≤ large₂ L := by
  have h := P.condE_le
  have hq := P.qd_pow
  have hx0 : 0 ≤ L.sc.x ^ (2 * L.Ct + 5) := Real.rpow_nonneg (x_pos L).le _
  have hq0 : (0 : ℝ) < D.host.q := lt_of_le_of_lt hx0 hq.1
  have hd0 : (0 : ℝ) < D.host.d := lt_of_le_of_lt hx0 hq.2
  have hq1 : (1 : ℝ) ≤ D.host.q := by
    have : 0 < D.host.q := by exact_mod_cast hq0
    exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ D.host.d := by
    have : 0 < D.host.d := by exact_mod_cast hd0
    exact_mod_cast this
  have hn : (1 : ℝ) ≤ D.host.QS := by exact_mod_cast D.host.QS_pos
  have hc : (LevelStarExponents.condE D : ℝ) = D.host.QS * D.host.q * D.host.d := by unfold LevelStarExponents.condE; push_cast; ring
  have hnd : (1 : ℝ) ≤ D.host.QS * D.host.d := by
    have := one_le_mul_of_one_le_of_one_le hn hd1; linarith
  have hnq : (1 : ℝ) ≤ D.host.QS * D.host.q := by
    have := one_le_mul_of_one_le_of_one_le hn hq1; linarith
  have hcq : (D.host.q : ℝ) ≤ LevelStarExponents.condE D := by
    rw [hc, show (D.host.QS : ℝ) * D.host.q * D.host.d = D.host.q * (D.host.QS * D.host.d) by ring]
    exact le_mul_of_one_le_right (by linarith) hnd
  have hcd : (D.host.d : ℝ) ≤ LevelStarExponents.condE D := by
    rw [hc, show (D.host.QS : ℝ) * D.host.q * D.host.d = D.host.d * (D.host.QS * D.host.q) by ring]
    exact le_mul_of_one_le_right (by linarith) hnq
  have hc1 : (1 : ℝ) ≤ LevelStarExponents.condE D := hq1.trans hcq
  have ht : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 150 := one_le_pow₀ (t_ge_one D)
  have hb := one_le_b L
  have hc36 : (LevelStarExponents.condE D : ℝ) ≤ (LevelStarExponents.condE D : ℝ) ^ 36 := by
    calc (LevelStarExponents.condE D : ℝ) = (LevelStarExponents.condE D : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (LevelStarExponents.condE D : ℝ) ^ 36 := pow_le_pow_right₀ hc1 (by norm_num)
  have hsq : L.sc.b ^ ((1 : ℝ) / 2) ≤ L.sc.b := by
    calc L.sc.b ^ ((1 : ℝ) / 2) ≤ L.sc.b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      _ = L.sc.b := Real.rpow_one _
  have hcb : (LevelStarExponents.condE D : ℝ) ≤ L.sc.b := by
    have : (LevelStarExponents.condE D : ℝ) ^ 36 ≤ (LevelStarExponents.condE D : ℝ) ^ 36 * (D.R.t : ℝ) ^ 150 :=
      le_mul_of_one_le_right (by positivity) ht
    linarith
  have hlb : Real.log L.sc.b = large₂ L := by rw [b_eq, Real.log_exp]
  constructor
  · calc Real.log D.host.q ≤ Real.log L.sc.b := Real.log_le_log hq0 (hcq.trans hcb)
      _ = large₂ L := hlb
  · calc Real.log D.host.d ≤ Real.log L.sc.b := Real.log_le_log hd0 (hcd.trans hcb)
      _ = large₂ L := hlb
end Formalism.MainNotions.TwistedPlaces
