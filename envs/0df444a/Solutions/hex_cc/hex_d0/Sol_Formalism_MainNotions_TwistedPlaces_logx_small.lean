-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.logx_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:24.197434+00:00
-- url     : https://prove2.me/submissions/fc42ab22-24c4-4ed1-8098-274afe66a6ab

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow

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
theorem _root_.solution : 2 * (C + 1) * (1 + Real.log L.sc.x) ≤ L.sc.x ^ L.sc.eps := by
  have hx := hL.x100
  have hlg := hL.lg
  have hl0 : 0 ≤ Real.log L.sc.x := Real.log_nonneg (by linarith)
  have hu : 3 ≤ (C + 3) * (1 + Real.log L.sc.x) := by nlinarith
  have h2 : 2 * (C + 1) * (1 + Real.log L.sc.x) ≤ ((C + 3) * (1 + Real.log L.sc.x)) ^ 2 := by nlinarith
  calc 2 * (C + 1) * (1 + Real.log L.sc.x) ≤ ((C + 3) * (1 + Real.log L.sc.x)) ^ 2 := h2
    _ = (C + 3) ^ 2 * (1 + Real.log L.sc.x) ^ 2 := by ring
    _ ≤ L.sc.x ^ L.sc.eps := hlg
end Formalism.MainNotions.TwistedPlaces
