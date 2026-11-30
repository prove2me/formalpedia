-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_rb__le_19d489dab6ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:01.149675+00:00
-- url     : https://prove2.me/submissions/6be4c5e9-1850-43c5-aa4a-4ffc10f23591

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_c9.hex_c3.Thm_Formalism_MainNotions_TwistedPlaces_lA_ge
import Theorems.hex_11.hex_e0.Thm_P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
import Theorems.hex_42.hex_24.Thm_Formalism_MainNotions_TwistedPlaces_log_x_ge_one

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
theorem _root_.solution : (D.R.r : ℝ) * L.sc.b' ≤ D.R.m * L.sc.b := by
  have h := rb'lA_le L P
  have hA1 : 1 ≤ lA L := (L_ge_one L).trans (lA_ge L)
  have hlx := log_x_ge_one L hC P hPar hL
  have h0 : 0 ≤ (D.R.r : ℝ) * L.sc.b' := by have := b'_pos L; positivity
  have : (D.R.r : ℝ) * L.sc.b' ≤ (D.R.r : ℝ) * L.sc.b' * lA L * Real.log L.sc.x := by
    have : 1 ≤ lA L * Real.log L.sc.x := by nlinarith
    calc (D.R.r : ℝ) * L.sc.b' = (D.R.r : ℝ) * L.sc.b' * 1 := by ring
      _ ≤ (D.R.r : ℝ) * L.sc.b' * (lA L * Real.log L.sc.x) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  linarith
end Formalism.MainNotions.TwistedPlaces
