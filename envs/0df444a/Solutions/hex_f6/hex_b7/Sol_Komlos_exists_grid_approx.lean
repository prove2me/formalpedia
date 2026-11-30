-- Prove2me | solution 1 for Komlos.exists_grid_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:56:38.366257+00:00
-- url     : https://prove2.me/submissions/6ae41ce1-97d2-4fd4-b27d-a9b566207f8f

module
public import Mathlib
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Theorems.hex_d3.hex_be.Thm_Komlos_exists_int_approx

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {d n : ℕ} (v : Fin n → Fin d → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (g : Fin n → Fin d → ℤ), 0 < N ∧ (∀ i k, |(g i k : ℝ) / N| ≤ |v i k|) ∧
      ∀ i k, |v i k - (g i k : ℝ) / N| ≤ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : 0 < N := Nat.cast_pos.1 ((one_div_pos.2 hη).trans hN)
  have happ (i : Fin n) (k : Fin d) := exists_int_approx (v i k) hN0
  choose g hg1 hg2 using happ
  refine ⟨N, g, hN0, hg1, ?_⟩
  intro i k
  exact (hg2 i k).trans ((one_div_le (Nat.cast_pos.2 hN0) hη).2 hN.le)
end Komlos
