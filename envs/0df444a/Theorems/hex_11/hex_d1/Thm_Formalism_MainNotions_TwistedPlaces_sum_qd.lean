-- Prove2me | Theorems.hex_11.hex_d1.Thm_Formalism_MainNotions_TwistedPlaces_sum_qd
-- name    : Formalism.MainNotions.TwistedPlaces.sum_qd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:25.163216+00:00
-- url     : https://prove2.me/theorems/11d19078-0c7c-5a22-9ac7-0b8634c4caca
-- title:
--   Twisted Places: sum qd
-- statement:
--   The Twisted Places construction uses the sum qd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L798-L823
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L798-L823

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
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

theorem Formalism.MainNotions.TwistedPlaces.sum_qd (T : Finset ℕ) (hT : ∀ l ∈ T, l = D.host.q ∨ l = D.host.d) :
    ∑ l ∈ T, Real.log l * (2 * C * D.R.f * D.R.m * L.sc.b) ≤ 4 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by sorry
