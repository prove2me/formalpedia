-- Prove2me | Theorems.hex_1b.hex_f2.Thm_Formalism_MainNotions_TwistedPlaces_ranks_le_U
-- name    : Formalism.MainNotions.TwistedPlaces.ranks_le_U
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:20.317147+00:00
-- url     : https://prove2.me/theorems/1bf2c933-51a5-553d-8076-14f075601c2d
-- title:
--   Twisted Places: ranks le U
-- statement:
--   The Twisted Places construction uses the ranks le U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L159-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L159-L191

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

theorem Formalism.MainNotions.TwistedPlaces.ranks_le_U : (D.R.n : ℝ) ≤ Ub L C ∧ (D.R.k : ℝ) ≤ Ub L C ∧ (D.R.t : ℝ) ≤ Ub L C ∧
    (D.R.m : ℝ) ≤ Ub L C ∧ (D.R.f : ℝ) ≤ 2 * Ub L C ∧ (D.R.r : ℝ) ≤ 2 * Ub L C ∧
    (D.R.N D.R.m : ℝ) + D.R.t ≤ 4 * Ub L C ^ 2 ∧ (D.R.nV : ℝ) ≤ 4 * Ub L C ^ 2 := by sorry
