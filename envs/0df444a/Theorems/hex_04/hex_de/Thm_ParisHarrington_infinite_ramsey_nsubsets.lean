-- Prove2me | Theorems.hex_04.hex_de.Thm_ParisHarrington_infinite_ramsey_nsubsets
-- name    : ParisHarrington.infinite_ramsey_nsubsets
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T10:52:17.097338+00:00
-- url     : https://prove2.me/theorems/04debd76-037c-5f2c-a8b3-2ac4a057d825
-- title:
--   The infinite Ramsey theorem for n-element subsets (Ramsey 1930)
-- statement:
--   # Milestone 1 — the infinite Ramsey theorem for n-element subsets (Ramsey 1930)
--
--   **Statement.**
--   `ParisHarrington.infinite_ramsey_nsubsets (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (c : NatColoring n k) : ∃ T : Set ℕ, T.Infinite ∧ SetHomogeneousOn c T`
--
--   Verbatim context (MathWorld): the strengthened theorem's truth rests on the infinite
--   Ramsey theorem, per the model-theoretic and compactness discussion on the page; the
--   finite strengthened statement follows from its infinite counterpart.
--
--   **Derivation from the platform's proved reference.**  The published theorem
--   `infinite_ramsey` (id `06feb6b9-13ec-4218-af01-6a1fd5efc1b8`, status **Proved**) is:
--
--   ```lean
--   theorem infinite_ramsey [Finite κ] (r : ℕ) (c : Finset ℕ → κ) {M : Set ℕ}
--       (hM : M.Infinite) :
--       ∃ N ⊆ M, N.Infinite ∧ ∃ col : κ, ∀ t : Finset ℕ, ↑t ⊆ N → t.card = r → c t = col
--   ```
--
--   It is stated for colorings of *all* finite subsets (`Finset ℕ → κ`) of an infinite
--   ground set `M`.  Our `NatColoring n k` colors only the $n$-element subsets.  The
--   reduction is elementary:
--
--   - extend the partial coloring `c` to a total coloring `c' : Finset ℕ → κ` by
--     `fun s => if h : s.card = n then c ⟨s, h⟩ else default` (`Part`-style extension via
--     `dif` or by cases on `s.card = n`);
--   - apply `infinite_ramsey` with `M := Set.univ` (`Set.univ.infinite`, `k > 0` so
--     `Finite (Fin k)`), obtaining an infinite homogeneous `N` with common color `col`;
--   - `T := N` is infinite and homogeneous for the *restricted* coloring because every
--     $n$-element `s ⊆ T` satisfies `s.card = n`, so the `dite` picks the `c` branch.
--
--   **Proof strategy.**  Fully formal as above; no new mathematics beyond unpacking the
--   subtyping (`{s : Finset ℕ // s.card = n}` vs `Finset ℕ`) and the degenerate-color
--   convention for non-$n$-element subsets (any default color works, since
--   `SetHomogeneousOn` only quantifies over $n$-element subsets).
-- source:
--   Derived from the platform's proved theorem infinite_ramsey (F. P. Ramsey, "On a problem of formal logic", Proc. London Math. Soc. 30 (1930) 264-286)

import Definitions.hex_6c.hex_b2.Def_ph_core

/-!
# Milestone 1 (known): the infinite Ramsey theorem for n-element subsets

F. P. Ramsey (1930).  Every k-coloring of the n-element subsets of ℕ (n, k ≥ 1) has an
infinite homogeneous set.  This is the engine of the truth half of the Paris-Harrington
theorem: MathWorld's "easily provable in the second-order arithmetic" is exactly this
infinitary argument.

Derivable from the published platform theorem `infinite_ramsey` (status Proved):

```
theorem infinite_ramsey [Finite κ] (r : ℕ) (c : Finset ℕ → κ)
    {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧ ∃ col : κ, ∀ t : Finset ℕ, ↑t ⊆ N → t.card = r → c t = col
```

by extending the partial coloring `NatColoring n k` to all finite sets (arbitrary color
off the `n`-element domain) and taking `M := univ`.
-/

namespace ParisHarrington

/-- **M1 (known — Ramsey 1930).**  For every `k`-coloring of the `n`-element subsets of
`ℕ` (`n, k ≥ 1`) there is an infinite homogeneous set. -/
theorem infinite_ramsey_nsubsets (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (c : NatColoring n k) :
    ∃ T : Set ℕ, T.Infinite ∧ SetHomogeneousOn c T := by
  sorry

end ParisHarrington
