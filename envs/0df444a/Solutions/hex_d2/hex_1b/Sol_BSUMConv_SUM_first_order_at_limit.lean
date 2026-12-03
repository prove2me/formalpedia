-- Prove2me | solution 1 for BSUMConv.SUM.first_order_at_limit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:46.393354+00:00
-- url     : https://prove2.me/submissions/1539a3ba-9776-4270-8b41-0ff33b971c44

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_0d.hex_57.Def_TsengBCD_Stationary_Setting
import Definitions.hex_a5.hex_2b.Def_BSUMConv_SUM_Setting

set_option autoImplicit false

open BSUMConv.SUM TsengBCD.Stationary Filter Topology

theorem solution {m : ℕ} (Xset : Set (EuclideanSpace ℝ (Fin m)))
    (hconv : Convex ℝ Xset)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (hzX : z ∈ Xset)
    (hmin : ∀ y ∈ Xset, u z z ≤ u y z) :
    ∀ d : EuclideanSpace ℝ (Fin m), z + d ∈ Xset →
      0 ≤ dirDeriv (fun x => (u x z : EReal)) z d := by
  intro d hd
  unfold dirDeriv
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hlt] with t ht0 ht1
  have hmem : z + t • d ∈ Xset :=
    hconv.add_smul_mem hzX hd ⟨ht0.le, ht1.le⟩
  have hdiff : (0 : EReal) ≤ (u (z + t • d) z : EReal) - (u z z : EReal) := by
    rw [← EReal.coe_sub]
    exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (hmin _ hmem))
  exact EReal.mul_nonneg hdiff (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht0.le))
