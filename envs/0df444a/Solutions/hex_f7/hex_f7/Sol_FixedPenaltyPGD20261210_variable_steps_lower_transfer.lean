-- Prove2me | solution 1 for FixedPenaltyPGD20261210.variable_steps_lower_transfer
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T20:34:31.214073+00:00
-- url     : https://prove2.me/submissions/a2e9eb0d-6d73-4f57-ae48-bb416bf96c1c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Theorems.hex_36.hex_22.Thm_FixedPenaltyPGD20261210_scaled_trace_transfer

open Filter
open scoped Topology
open PGDMap20261031 FixedPenaltyPGD20261210

theorem solution : ScheduleRatioTransfer := by
  intro d r L N gamma hr hnon hL hN hstep u hu epsilon hε
  rcases hu with ⟨f, g, x, hSmooth, hTraj, hDec, rfl⟩
  obtain ⟨F, G, xs, scale, hvalid, hres, hdec⟩ :=
    scaled_trace_transfer d r L N gamma hr hnon hL hN hstep f g x hSmooth hTraj
  have hratio := hres.div (tendsto_const_nhds.mul hdec) (mul_pos hL hDec).ne'
  have hPos : ∀ᶠ j in atTop, 0 < decrease r (F j) (xs j) N / (scale j)^2 :=
    hdec.eventually (Ioi_mem_nhds hDec)
  have hclose := Metric.tendsto_nhds.1 hratio epsilon hε
  obtain ⟨j, hjPos, hjClose⟩ := (hPos.and hclose).exists
  obtain ⟨hScale, hSmooth', hTraj'⟩ := hvalid j
  have hp : 0 < (scale j)^2 := by positivity
  have hdec' : 0 < decrease r (F j) (xs j) N := (div_pos_iff_of_pos_right hp).1 hjPos
  let out := finalResidual gamma (xs j) N / (L * decrease r (F j) (xs j) N)
  refine ⟨out, ⟨F j, G j, xs j, hSmooth', hTraj', hdec', rfl⟩, ?_⟩
  have heq : finalResidual gamma (xs j) N / (scale j)^2 /
      (L * (decrease r (F j) (xs j) N / (scale j)^2)) = out := by
    dsimp only [out]
    field_simp [hp.ne', hL.ne', hdec'.ne']
  rw [Real.dist_eq] at hjClose
  change |finalResidual gamma (xs j) N / (scale j)^2 /
      (L * (decrease r (F j) (xs j) N / (scale j)^2)) -
      finalResidual gamma x N / (L * decrease (quadraticPenalty 1 (bestModulus r)) f x N)| <
        epsilon at hjClose
  rwa [heq] at hjClose
