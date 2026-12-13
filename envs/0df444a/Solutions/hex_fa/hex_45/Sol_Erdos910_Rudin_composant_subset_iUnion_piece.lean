-- Prove2me | solution 1 for Erdos910.Rudin.composant_subset_iUnion_piece
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:22.414797+00:00
-- url     : https://prove2.me/submissions/ee69deb4-945c-4ab2-8979-a150284c7ff4

import Mathlib
import Definitions.hex_66.hex_69.Def_Rudin_Composants

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E] {K : Set E}
theorem solution (q : ℕ → E) (hqd : K ⊆ closure (range q)) (p : E) :
    composant K p ⊆ ⋃ (m : ℕ) (n : ℕ), piece K (q m) (1 / ((n : ℝ) + 1)) p := by
  rintro x ⟨C, ⟨hC, hpC, hCK, hCne⟩, hxC⟩
  obtain ⟨z, hzK, hzC⟩ : ∃ z ∈ K, z ∉ C := by
    by_contra h
    push Not at h
    exact hCne (hCK.antisymm h)
  have hε : 0 < infDist z C := (hC.1.isClosed.notMem_iff_infDist_pos ⟨p, hpC⟩).1 hzC
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.1 (hqd hzK) (infDist z C / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < infDist z C / 2)
  have hsub : C ⊆ K \ ball (q m) (1 / ((n : ℝ) + 1)) := by
    intro c hc
    refine ⟨hCK hc, fun hcb => ?_⟩
    rw [mem_ball, dist_comm] at hcb
    have h1 : infDist z C ≤ dist z c := infDist_le_dist_of_mem hc
    have h2 := dist_triangle z (q m) c
    linarith
  exact mem_iUnion₂.2 ⟨m, n, subset_closure
    (hC.2.isPreconnected.subset_connectedComponentIn hpC hsub hxC)⟩
