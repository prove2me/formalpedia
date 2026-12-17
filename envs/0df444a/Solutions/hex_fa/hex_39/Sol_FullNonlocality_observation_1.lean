-- Prove2me | solution 1 for FullNonlocality.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:13:03.80074+00:00
-- url     : https://prove2.me/submissions/a2077d23-9316-4ab0-8f5e-ce63213cf5c9

import Mathlib
import Definitions.hex_0b.hex_da.Def_FullNonlocality_Antidistinguishable

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open FullNonlocality
/-- Observation 1 (arXiv:2604.26605v1, App. A, p. 10): a family `{ρ_j}_{j ∈ [n]}` is
antidistinguishable iff there is a measurement `{M_j}_{j ∈ [k]}` (any number `k` of outcomes)
each of whose elements annihilates some `ρ_j` (Eq. (A1)). Stated for positive semidefinite
families, which include states. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ρ : Fin n → Matrix ι ι ℂ) (hρ : ∀ j, (ρ j).PosSemidef) :
    IsAntidistinguishable ρ ↔
      ∃ (k : ℕ) (M : Fin k → Matrix ι ι ℂ), IsPOVM M ∧ ∀ j', ∃ j, (M j' * ρ j).trace = 0 := by
  constructor
  · rintro ⟨M, hM, hzero⟩
    exact ⟨n, M, hM, fun j' => ⟨j', hzero j'⟩⟩
  · rintro ⟨k, M, ⟨hpsd, hsum⟩, hz⟩
    choose f hf using hz
    refine ⟨fun i => ∑ j' ∈ Finset.univ.filter (fun j' => f j' = i), M j', ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact Matrix.posSemidef_sum _ (fun j' _ => hpsd j')
    · rw [Finset.sum_fiberwise Finset.univ f M]
      exact hsum
    · intro i
      rw [Finset.sum_mul, Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_filter] at hj'
      rw [← hj'.2]
      exact hf j'
