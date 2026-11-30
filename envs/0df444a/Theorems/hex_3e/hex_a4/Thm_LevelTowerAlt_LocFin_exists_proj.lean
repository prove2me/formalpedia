-- Prove2me | Theorems.hex_3e.hex_a4.Thm_LevelTowerAlt_LocFin_exists_proj
-- name    : LevelTowerAlt.LocFin.exists_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:49.699363+00:00
-- url     : https://prove2.me/theorems/3ea46d49-b519-4e5d-bbc8-92156377c78e
-- title:
--   Loc Fin: exists proj
-- statement:
--   The Loc Fin construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L38-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L38-L90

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

theorem LevelTowerAlt.LocFin.exists_proj (e : Module.Basis (Fin N) ℤ Λ) {v : Fin m → Λ} {A : Set Λ}
    (hA : ∀ x, x ∈ A ↔ ∃ y : Fin m → ℤ, ∑ i, y i • v i = x)
    (hsat : ∀ (x : Λ) (n : ℤ), n ≠ 0 → n • x ∈ A → x ∈ A)
    (hd : 0 < (coords e v * (coords e v)ᵀ).det) :
    ∃ Q : Matrix (Fin N) (Fin N) ℤ, (∀ i j, |Q i j| ≤ (coords e v * (coords e v)ᵀ).det) ∧
      A = {x | Q *ᵥ (fun k => e.repr x k) = (coords e v * (coords e v)ᵀ).det • fun k => e.repr x k} := by sorry
