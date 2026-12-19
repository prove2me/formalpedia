-- Prove2me | solution 1 for AirrW2MarkovTypeMax.maxDisp_t0_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:30.182573+00:00
-- url     : https://prove2.me/submissions/342f4e9c-5d9e-4a79-be14-551ba343edf9

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8e.hex_b7.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

theorem solution {m : ℕ} {X : Type} [MetricSpace X]
    (C : RevChain m) (f : Fin m → X) (p : ℝ) (hp : 0 < p) :
    maxDisp C f p 0 = 0 := by
  unfold maxDisp pathMaxDist
  apply Finset.sum_eq_zero
  intro γ _
  have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
      (fun k : Fin 1 => dist (f (γ k)) (f (γ 0))) = 0 := by
    apply le_antisymm
    · apply Finset.sup'_le; intro k _
      have hk : k = 0 := Fin.eq_zero k
      rw [hk, dist_self]
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) (by rw [dist_self])
  rw [hsup, Real.zero_rpow (ne_of_gt hp), mul_zero]
