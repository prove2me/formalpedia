-- Prove2me | solution 1 for mob_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:15.086747+00:00
-- url     : https://prove2.me/submissions/2d54add5-b235-4c04-982e-816cc9194b4f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_51.hex_15.Thm_mob_neg_mob

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric
theorem _root_.solution {a : ℂ} (ha : ‖a‖ < 1) : Set.InjOn (mob a) (ball 0 1) := by
  intro z hz w hw h
  rw [mem_ball_zero_iff] at hz hw
  rw [← mob_neg_mob ha hz, ← mob_neg_mob ha hw, h]
