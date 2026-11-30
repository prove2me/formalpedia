-- Prove2me | Theorems.hex_0c.hex_db.Thm_GlobalTheory_CompanionTheory_SobCube_update_mem_cube
-- name    : GlobalTheory.CompanionTheory.SobCube.update_mem_cube
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:22:18.226201+00:00
-- url     : https://prove2.me/theorems/0cdb643f-8953-524a-8d23-f1f082903101
-- title:
--   Sob Cube: update mem cube
-- statement:
--   The Sob Cube construction uses the update mem cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L191-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L191-L202

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube

theorem GlobalTheory.CompanionTheory.SobCube.update_mem_cube {ι : Type} [DecidableEq ι] {ε : ℝ} {x : ι → ℝ}
    (hx : x ∈ Set.Icc (0 : ι → ℝ) (fun _ => ε)) (i : ι) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) ε) :
    Function.update x i s ∈ Set.Icc (0 : ι → ℝ) (fun _ => ε) := by sorry
