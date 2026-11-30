-- Prove2me | solution 1 for not_isCompact_Ici_zero_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:37:08.813478+00:00
-- url     : https://prove2.me/submissions/3ee6742e-f938-44af-97be-10934c42bffd

import Mathlib
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact

set_option autoImplicit true
open Set
theorem _root_.solution : ¬ IsCompact (Ici (0 : ℝ)) := by
  classical
  intro hIci0
  -- Open cover U n = (-∞, n)
  let U : ℕ → Set ℝ := fun n => Iio (n : ℝ)
  have hUopen : ∀ n, IsOpen (U n) := fun _ => isOpen_Iio

  -- This open cover really does cover `[0, ∞)`.
  have hCover : Ici (0 : ℝ) ⊆ ⋃ n : ℕ, U n := by
    intro x hx
    -- For any real x, there exists n : ℕ with x < n.
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine mem_iUnion.mpr ?_
    exact ⟨n, hn⟩

  -- By compactness, we get a finite subcover.
  obtain ⟨s, hs⟩ := hIci0.elim_finite_subcover U hUopen hCover
  -- s : Finset ℕ, hs : Ici (0 : ℝ) ⊆ ⋃ n ∈ s, U n

  -- Let N be the supremum (i.e., max) of the finite set s.
  let N : ℕ := s.sup id

  -- N (as a real) is in `[0, ∞)`.
  have hNmem : (N : ℝ) ∈ Ici (0 : ℝ) := by
    have : (0 : ℝ) ≤ N := by exact_mod_cast Nat.zero_le N
    exact this

  -- But N is *not* in the finite union ⋃ n ∈ s, U n.
  have hNnot : (N : ℝ) ∉ ⋃ n ∈ s, U n := by
    intro hmem
    -- From membership in the union, pick some n ∈ s with (N : ℝ) < n.
    rcases mem_iUnion.mp hmem with ⟨n, hmem'⟩
    rcases mem_iUnion.mp hmem' with ⟨hn_in_s, hmemU⟩
    -- hmemU says (N : ℝ) < n, since U n = Iio n.
    have hlt : (N : ℝ) < n := hmemU
    -- But by definition of N as sup over s, every n ∈ s satisfies n ≤ N.
    have hle : n ≤ N := by
      -- `le_sup` says `id n ≤ s.sup id` for n ∈ s.
      simpa [N] using (Finset.le_sup (s := s) (f := id) hn_in_s)
    -- So we get (N : ℝ) < n ≤ N, hence (N : ℝ) < (N : ℝ), contradiction.
    have hcontr : (N : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le hlt (by exact_mod_cast hle)
    exact lt_irrefl _ hcontr

  -- But hs says the finite subcover covers `[0, ∞)`, so it must contain N.
  exact hNnot (hs hNmem)
