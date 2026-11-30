-- Prove2me | Theorems.hex_40.hex_c4.Thm_GJKKL_bnd_def
-- name    : GJKKL.bnd_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:40:28.392515+00:00
-- url     : https://prove2.me/theorems/40c40617-7e87-4afd-ba9f-aaf34444cd6d
-- title:
--   GJKKL: bnd def
-- statement:
--   The GJKKL construction uses the bnd def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Trajectory/Tracking.lean#L88-L90
-- source:
--   https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Trajectory/Tracking.lean#L88-L90

module
public import Definitions.hex_0f.hex_a3.Def_GJKKL_Trajectory_Increments
public import Definitions.hex_62.hex_6f.Def_GJKKL_History_FirstFailure
public import Definitions.hex_25.hex_76.Def_GJKKL_Greedy_Counting
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking
set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset History Pseudorandom
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem GJKKL.bnd_def (k : ℕ) (dh δ : ℕ → ℝ) (t : ℕ) :
    bnd V k dh δ t = ((k : ℝ) - 1) * (dh t + δ t) ^ 2 / (aPar V k t * (dh t - δ t)) +
      ((dh t - dh (t + 1)) + (δ (t + 1) - δ t)) := by sorry
