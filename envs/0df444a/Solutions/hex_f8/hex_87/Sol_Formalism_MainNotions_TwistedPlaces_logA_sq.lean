-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.logA_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:42:24.564995+00:00
-- url     : https://prove2.me/submissions/639b9268-6ed2-4833-8cbf-b4f9b9a96aeb

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_c9.hex_c3.Thm_Formalism_MainNotions_TwistedPlaces_lA_ge
import Theorems.hex_3d.hex_9f.Thm_Formalism_MainNotions_TwistedPlaces_log_lA_le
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
theorem _root_.solution : (3 + Real.log (lA L)) ^ 2 ≤ large₂ L := by
  have h := log_lA_le L P hPar
  have hA := Real.log_nonneg ((L_ge_one L).trans (lA_ge L))
  have hl := log_x_ge_one L hC P hPar hL
  have h1 : 3 + Real.log (lA L) ≤ (C + 3) * (1 + Real.log L.sc.x) := by nlinarith
  have h2 := hL.lg
  have : large₂ L = L.sc.x ^ L.sc.eps := rfl
  calc (3 + Real.log (lA L)) ^ 2 ≤ ((C + 3) * (1 + Real.log L.sc.x)) ^ 2 := by
        gcongr
    _ = (C + 3) ^ 2 * (1 + Real.log L.sc.x) ^ 2 := by ring
    _ ≤ large₂ L := by rw [this]; exact h2
end Formalism.MainNotions.TwistedPlaces
