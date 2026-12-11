-- Prove2me | solution 1 for Golovanov2026ParallelSum.nilpotent_output_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:35:51.032859+00:00
-- url     : https://prove2.me/submissions/48de211f-2bae-430e-93b7-002188bfdfb4

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Theorems.hex_9e.hex_13.Thm_Golovanov2026ParallelSum_rank_kernel_image
import Mathlib

open Matrix Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum.IndexBound

/-- For a nilpotent endomorphism `f` whose kernel has dimension at least `2`, the kernels of the
powers grow strictly until they are everything: `f ^ k = 0` or `dim ker (f ^ k) ≥ k + 1`. -/
theorem ker_pow_growth {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (hf : IsNilpotent f)
    (hker : 2 ≤ Module.finrank K (LinearMap.ker f)) (k : ℕ) (hk : 1 ≤ k) :
    f ^ k = 0 ∨ k + 1 ≤ Module.finrank K (LinearMap.ker (f ^ k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    right
    rw [pow_one]
    exact hker
  | succ k hk ih =>
    rcases ih with h | h
    · left
      rw [pow_succ, h, zero_mul]
    · by_cases heq : LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1))
      · left
        obtain ⟨n, hn⟩ := hf
        have h1 : LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + n)) :=
          Module.End.ker_pow_constant heq n
        have h2 : f ^ (k + n) = 0 := by rw [pow_add, hn, mul_zero]
        rw [h2, LinearMap.ker_zero, LinearMap.ker_eq_top] at h1
        rw [pow_succ, h1, zero_mul]
      · right
        have hle : LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
          rw [pow_succ']
          exact LinearMap.ker_le_ker_comp _ _
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle heq)
        omega

/-- A nilpotent endomorphism of an `m`-dimensional space (`m ≥ 2`) whose kernel has dimension at
least `2` satisfies `f ^ (m - 1) = 0`. -/
theorem pow_pred_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (hf : IsNilpotent f)
    (hker : 2 ≤ Module.finrank K (LinearMap.ker f)) (hV : 2 ≤ Module.finrank K V) :
    f ^ (Module.finrank K V - 1) = 0 := by
  rcases ker_pow_growth f hf hker (Module.finrank K V - 1) (by omega) with h | h
  · exact h
  · have hle := Submodule.finrank_le (LinearMap.ker (f ^ (Module.finrank K V - 1)))
    have htop : LinearMap.ker (f ^ (Module.finrank K V - 1)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    exact LinearMap.ker_eq_top.1 htop

end Golovanov2026ParallelSum.IndexBound

open Golovanov2026ParallelSum.IndexBound

theorem solution (m : ℕ) (hm : 2 ≤ m) (N C : Matrix (Fin m) (Fin m) ℂ) (hN : IsNilpotent N)
    (hC : IsNilpotent C) (hS : IsUnit (N + C)) (hν : IsNilpotent (parallelSum N C)) :
    parallelSum N C ^ (m - 1) = 0 := by
  have hrank : (parallelSum N C).rank ≤ m - 2 := (rank_kernel_image N C hS).2.2.2.2 hN hC
  have hfin : Module.finrank ℂ (Fin m → ℂ) = m := Module.finrank_fin_fun ℂ
  have hnil : IsNilpotent (Matrix.toLin' (parallelSum N C)) := by
    obtain ⟨k, hk⟩ := hν
    exact ⟨k, by rw [← Matrix.toLin'_pow, hk, map_zero]⟩
  have hker : 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (parallelSum N C))) := by
    have r := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (parallelSum N C))
    rw [hfin] at r
    have d : (parallelSum N C).rank
        = Module.finrank ℂ (LinearMap.range (Matrix.toLin' (parallelSum N C))) := rfl
    omega
  have h := pow_pred_eq_zero (Matrix.toLin' (parallelSum N C)) hnil hker (by rw [hfin]; exact hm)
  rw [hfin, ← Matrix.toLin'_pow] at h
  exact (LinearEquiv.map_eq_zero_iff _).1 h
