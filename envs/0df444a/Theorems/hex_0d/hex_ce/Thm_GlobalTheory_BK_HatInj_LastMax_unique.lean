-- Prove2me | Theorems.hex_0d.hex_ce.Thm_GlobalTheory_BK_HatInj_LastMax_unique
-- name    : GlobalTheory.BK.HatInj.LastMax.unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:53:54.591676+00:00
-- url     : https://prove2.me/theorems/0dcef2d4-003d-5e4e-af60-76332a4013bc
-- title:
--   Last Max: unique
-- statement:
--   The Last Max construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean#L10-L14

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj

theorem GlobalTheory.BK.HatInj.LastMax.unique {w : ℕ → ℝ} {d d' : ℕ} (h : LastMax w d) (h' : LastMax w d') : d = d' := by sorry
