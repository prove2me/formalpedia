-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.r_mul_eta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:22.240492+00:00
-- url     : https://prove2.me/submissions/6cd8a957-0d9a-4785-91ce-9f79c59ac366

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_01.hex_92.Thm_Formalism_MainNotions_TwistedPlaces_r_le_N
import Theorems.hex_d5.hex_5a.Thm_Formalism_MainNotions_TwistedPlaces_etaP_le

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
theorem _root_.solution : (D.R.r : ℝ) * eta₃ L ≤ 4 * D.R.m * L.sc.w'' D.R.n := by
  have h := P.Neta
  have he := etaP_le L P
  have hr := r_le_N D
  have hde := L.thickDensity_le_one
  have := L.thickDensity_pos
  have hw := w''_nonneg L
  have hm := m_ge_one D
  have : (D.R.r : ℝ) * eta₃ L ≤ D.R.N D.R.m * (4 * L.etaSz) := by
    have := etaP_nonneg L
    have : (0 : ℝ) ≤ D.R.r := by positivity
    nlinarith [L.etaSz_pos]
  have : L.de2 * D.R.m * L.sc.w'' D.R.n ≤ D.R.m * L.sc.w'' D.R.n := by
    have : 0 ≤ (D.R.m : ℝ) * L.sc.w'' D.R.n := by positivity
    nlinarith
  nlinarith
end Formalism.MainNotions.TwistedPlaces
