-- Prove2me | Theorems.hex_08.hex_15.Thm_LevelTowerAlt_LocFin_eq_of_repr
-- name    : LevelTowerAlt.LocFin.eq_of_repr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:45.181789+00:00
-- url     : https://prove2.me/theorems/08158a78-e263-4e25-a0a6-3486b93870c3
-- title:
--   Loc Fin: eq of repr
-- statement:
--   The Loc Fin construction uses the eq of repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L18-L20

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

theorem LevelTowerAlt.LocFin.eq_of_repr (e : Module.Basis (Fin N) ℤ Λ) {x y : Λ}
    (h : (fun k => e.repr x k) = fun k => e.repr y k) : x = y := by sorry
