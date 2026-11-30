-- Prove2me | solution 1 for Erdos183.triangleRamseyNumber_forces
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-04T00:21:55.13955+00:00
-- url     : https://prove2.me/submissions/f11cbbab-9dac-4cd4-b7c9-40dd55b2ea8b

import Definitions.hex_c9.hex_c4.Def_erdos183_core
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Data.Nat.Lattice
import Theorems.hex_6d.hex_49.Thm_Erdos183_forcesMonochromaticTriangle_succ
import Theorems.hex_16.hex_2b.Thm_Erdos183_forcesMonochromaticTriangle_zero

open Filter Finset SimpleGraph
open scoped Topology

namespace Erdos183

theorem exists_forcesMonochromaticTriangle (k : ℕ) :
    ∃ n : ℕ, ForcesMonochromaticTriangle n k := by
  induction k with
  | zero =>
      exact ⟨2, forcesMonochromaticTriangle_zero⟩
  | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨1 + (k + 1) * n, forcesMonochromaticTriangle_succ hn⟩

end Erdos183

open Erdos183

theorem solution (k : ℕ) :
    ForcesMonochromaticTriangle (triangleRamseyNumber k) k := by
  exact Nat.sInf_mem (exists_forcesMonochromaticTriangle k)
