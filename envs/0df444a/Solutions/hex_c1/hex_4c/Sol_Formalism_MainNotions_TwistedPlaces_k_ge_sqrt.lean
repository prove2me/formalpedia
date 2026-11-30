-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.k_ge_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:52:47.861809+00:00
-- url     : https://prove2.me/submissions/bb979fd1-626b-46ac-9256-cfe655af63bc

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one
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
theorem _root_.solution : L.sc.x ^ ((1 : ℝ) / 2) ≤ D.R.k := by
  have h := P.k_ge_mx
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hl := log_x_ge_one L hC P hPar hL
  have hs : 0 ≤ L.sc.x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (x_pos L).le _
  have hml : 1 ≤ (D.R.m : ℝ) * Real.log L.sc.x := by nlinarith
  calc L.sc.x ^ ((1 : ℝ) / 2) = 1 * L.sc.x ^ ((1 : ℝ) / 2) := (one_mul _).symm
    _ ≤ ((D.R.m : ℝ) * Real.log L.sc.x) * L.sc.x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hml hs
    _ = (D.R.m : ℝ) * L.sc.x ^ ((1 : ℝ) / 2) * Real.log L.sc.x := by ring
    _ ≤ D.R.k := h
end Formalism.MainNotions.TwistedPlaces
