-- Prove2me | Theorems.hex_39.hex_f9.Thm_GroundTheory_Global_DirichletHecke_toZModPow_eq_one_of_norm_le
-- name    : GroundTheory.Global.DirichletHecke.toZModPow_eq_one_of_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:49.205471+00:00
-- url     : https://prove2.me/theorems/39f9149c-bf02-55ba-acc4-314ca82992df
-- title:
--   Dirichlet Hecke: to ZMod Pow eq one of norm le
-- statement:
--   The Dirichlet Hecke construction uses the to ZMod Pow eq one of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L92-L99

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {p : ℕ} [Fact p.Prime]

theorem GroundTheory.Global.DirichletHecke.toZModPow_eq_one_of_norm_le {u : ℤ_[p]} {k : ℕ}
    (h : ‖(u : ℚ_[p]) - 1‖ ≤ ((p : ℝ) ^ k)⁻¹) : PadicInt.toZModPow k u = 1 := by sorry
