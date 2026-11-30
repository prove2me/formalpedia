-- Prove2me | Theorems.hex_45.hex_47.Thm_LevelTowerAlt_LocFin_det_bound
-- name    : LevelTowerAlt.LocFin.det_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:40.890095+00:00
-- url     : https://prove2.me/theorems/4547dd19-83a7-4e86-87ad-eadaf9512d7f
-- title:
--   Loc Fin: det bound
-- statement:
--   The Loc Fin construction uses the det bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L133-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L133-L162

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}

theorem LevelTowerAlt.LocFin.det_bound (B : Matrix (Fin m) (Fin N) ℤ) (hB : (B * Bᵀ).det ≠ 0) (S : Matrix (Fin N) (Fin N) ℝ)
    (hS : Sᵀ = S) {c : ℝ} (hc : 0 < c) (h : ∀ x : Fin N → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x) :
    0 < (B * Bᵀ).det ∧ c ^ m * ((B * Bᵀ).det : ℝ) ≤
      (B.map (Int.castRingHom ℝ) * S * (B.map (Int.castRingHom ℝ))ᵀ).det := by sorry
