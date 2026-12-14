-- Prove2me | solution 1 for ArithmeticKakeya.entropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T18:01:27.704867+00:00
-- url     : https://prove2.me/submissions/f8e9bf79-e38d-4978-8d8d-bc9d5f6691df

import Mathlib
import Definitions.hex_df.hex_2b.Def_ArithmeticKakeya_Defs

open scoped BigOperators Classical
open Finset

private theorem p2m_fiber_mass {n : ℕ} (weight output : Fin n → ℝ)
    (hsum : ∑ i, weight i = 1) :
    ∑ z ∈ univ.image output, (∑ i ∈ univ.filter (fun i => output i = z), weight i) = 1 := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem output hi), hsum]

theorem solution {n : ℕ} (weight output : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) :
    0 ≤ ArithmeticKakeya.entropy weight output := by
  classical
  let s := (univ : Finset (Fin n)).image output
  let p := fun z => ∑ i ∈ univ.filter (fun i => output i = z), weight i
  have h0 : ∀ z, 0 ≤ p z := fun z => sum_nonneg (fun i _ => hw i)
  have h1 : ∑ z ∈ s, p z = 1 := p2m_fiber_mass weight output hsum
  change 0 ≤ -(∑ z ∈ s, p z * Real.log (p z))
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro z hz
  have hz1 : p z ≤ 1 := by
    rw [← h1]
    exact single_le_sum (fun j _ => h0 j) hz
  exact mul_nonpos_of_nonneg_of_nonpos (h0 z) (Real.log_nonpos (h0 z) hz1)

