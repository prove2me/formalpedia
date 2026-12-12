-- Prove2me | solution 1 for ExPostPrivacy.paths
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:35:30.300582+00:00
-- url     : https://prove2.me/submissions/7e984a28-1465-4660-9aa5-e3701f1688a7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_a5.Thm_ExPostPrivacy_laplace_extension
import Theorems.hex_29.hex_e4.Thm_ExPostPrivacy_vector_brownian_grid
import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution (d : ℕ) (g : Schedule) :
    (∃ μ : Measure (Trace d), LaplacePath g μ) ∧
    (∃ ν : Measure (Trace d), BrownianPath g ν) := by
  obtain ⟨Ω,m,μ,B,_,hb⟩ := vector_brownian_grid d
  refine ⟨laplace_extension g ?_, _, hb g⟩
  intro n
  let u : Schedule := ⟨fun i => g.t (min i n),fun i => g.pos _,
    fun _ _ h => g.dec (min_le_min_right _ h)⟩
  have hu (i : ℕ) : g.t n ≤ u.t i ∧ u.t i ≤ g.t 0 :=
    ⟨g.dec (min_le_right _ _),g.dec (Nat.zero_le _)⟩
  have hh (i : ℕ) (hi : i ≤ n) : u.t i = g.t i := by
    simp [u,min_eq_left hi]
  have hstep := (whitehouse_theorem_D_1 (g.t n) (g.t 0) (g.pos n)
    (g.dec (Nat.zero_le n))).2.2 d u hu
  exact ⟨u,_,hh,hstep⟩
