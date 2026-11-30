-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_w___d0ba1b55a598
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:04.567934+00:00
-- url     : https://prove2.me/submissions/39e82720-fbc6-4839-b111-865827bb4696

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_TwistedPlaces_log_le_x
import Theorems.hex_9d.hex_e7.Thm_Formalism_MainNotions_TwistedPlaces_n_le
import Theorems.hex_07.hex_60.Thm_P2M_Formalism_MainNotions_TwistedPlaces_w___eq_efbe48e14c3d
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution : large₂ L ≤ L.sc.w'' D.R.n / L.sc.x := by
  have hx := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have hnC := n_le L hC P hPar hL
  have hLx := log_le_x L hC P hPar hL
  have hn : (1 : ℝ) ≤ D.R.n := n_ge_one D
  have hXb := hL.Xb
  have hXp : 0 < L.sc.X' := by
    show 0 < Real.exp _
    exact Real.exp_pos _
  have hXe : L.sc.X' = Real.exp (L.sc.x ^ (L.sc.eps / 3)) := rfl
  have hbe : L.sc.b = Real.exp (L.sc.x ^ L.sc.eps) := rfl
  have hpow : L.sc.x ^ (C + 2) = L.sc.x ^ C * L.sc.x ^ 2 := by
    rw [Real.rpow_add hx0, Real.rpow_two]
  have hA : (D.R.n : ℝ) * L.sc.x ≤ L.sc.x ^ C * L.sc.x := mul_le_mul_of_nonneg_right hnC hx0.le
  have hB : L.sc.X' * ((D.R.n : ℝ) * L.sc.x) ≤ L.sc.X' * (L.sc.x ^ C * L.sc.x) :=
    mul_le_mul_of_nonneg_left hA hXp.le
  have hC0 : 0 ≤ L.sc.X' * ((D.R.n : ℝ) * L.sc.x) :=
    mul_nonneg hXp.le (mul_nonneg (Nat.cast_nonneg _) hx0.le)
  have h1 : large₂ L * (L.sc.X' * ((D.R.n : ℝ) * L.sc.x)) ≤ L.sc.x * (L.sc.X' * (L.sc.x ^ C * L.sc.x)) :=
    mul_le_mul hLx hB hC0 hx0.le
  have h2 : L.sc.x * (L.sc.X' * (L.sc.x ^ C * L.sc.x)) ≤ L.sc.b := by
    calc L.sc.x * (L.sc.X' * (L.sc.x ^ C * L.sc.x)) = L.sc.x ^ (C + 2) * L.sc.X' := by
          rw [hpow]
          ring
      _ ≤ L.sc.b := by
          rw [hXe, hbe]
          exact hXb
  rw [w''_eq L hC P hPar hL, div_div, le_div_iff₀ (mul_pos (mul_pos hXp (by linarith)) hx0)]
  calc large₂ L * (L.sc.X' * D.R.n * L.sc.x) = large₂ L * (L.sc.X' * ((D.R.n : ℝ) * L.sc.x)) := by ring
    _ ≤ _ := h1
    _ ≤ _ := h2
end Formalism.MainNotions.TwistedPlaces
