-- Prove2me | Theorems.hex_47.hex_b5.Thm_Formalism_MainNotions_TwistedPlaces_point_bound
-- name    : Formalism.MainNotions.TwistedPlaces.point_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:16.89527+00:00
-- url     : https://prove2.me/theorems/47b5717e-66a4-5265-9257-21ebe753748c
-- title:
--   Twisted Places: point bound
-- statement:
--   The Twisted Places construction uses the point bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L893-L996
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L893-L996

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
set_option maxHeartbeats 1000000
open Classical

theorem Formalism.MainNotions.TwistedPlaces.point_bound (tb : Tab L) (hA : AdmT L tb C P) (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    6 + UpperTheory.KStar.nuBudget D + Real.log (Formalism.MainNotions.N.hE D.host : ℝ) + Real.log (D.what₂.restRowsFiniteGroupCard : ℝ) +
      ∑ l ∈ S, Real.log l * lamG L tb C l ≤ 2000 * (C + 1) ^ 3 * (D.R.f * D.R.m * L.sc.b * large₂ L ^ 2) := by sorry
