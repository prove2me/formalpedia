-- Prove2me | solution 1 for Nikodym.LowerBound.exists_slice_stable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:41:36.338982+00:00
-- url     : https://prove2.me/submissions/d969e213-7195-4117-8310-547ead31f673

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_78.hex_80.Thm_Nikodym_LowerBound_slice_downClosed
import Theorems.hex_2f.hex_3f.Thm_Nikodym_LowerBound_slice_anti

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {S : Set (Fin (N + 1) → ℕ)}
    (hS : ∀ α ∈ S, ∀ β : Fin (N + 1) → ℕ, (∀ i, β i ≤ α i) → β ∈ S) :
    ∃ J : ℕ, ∀ j, J ≤ j → slice S j = slice S J := by
  by_contra! hcon
  choose f hf using hcon
  have hlt : ∀ J, J < f J := fun J ↦
    lt_of_le_of_ne (hf J).1 fun h ↦ (hf J).2 (by rw [← h])
  have hx : ∀ J, ∃ x, x ∈ slice S J ∧ x ∉ slice S (f J) := by
    intro J
    by_contra! h
    exact (hf J).2 (Set.Subset.antisymm (slice_anti hS (hf J).1) h)
  choose x hx using hx
  let g : ℕ → ℕ := fun n ↦ f^[n] 0
  have hg_succ : ∀ n, g (n + 1) = f (g n) := fun n ↦ Function.iterate_succ_apply' f n 0
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hg_succ]
    exact hlt _
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (α := Fin N → ℕ) fun n ↦ x (g n)
  have h1 : x (g n) ∈ slice S (f (g m)) := by
    refine slice_anti hS ?_ (hx (g n)).1
    rw [← hg_succ]
    exact hg.monotone hmn
  exact (hx (g m)).2 (slice_downClosed hS _ _ h1 _ hle)
end Nikodym.LowerBound
