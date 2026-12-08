-- Prove2me | Theorems.hex_40.hex_23.Thm_FaginSpectra_theorem_11
-- name    : FaginSpectra.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:52.632785+00:00
-- url     : https://prove2.me/theorems/4023faaa-5be2-5293-b0bb-0fc647b28a02
-- title:
--   Theorem 11: every $\mathrm P_1$ set of positive integers is the spectrum of a categorical sentence
-- statement:
--   If the set $S$ of positive integers is in $\mathrm P_1$, then there is a first-order sentence $\sigma$, categorical (at most one model up to isomorphism of each finite cardinality), whose spectrum is $S$.
--
--   Differences from the source:
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 11, p. 60 (PDF 19)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 11 (p. 60, PDF 19). If the set `S` of positive integers is in `P₁`, then there is a
categorical sentence with spectrum `S`. -/
theorem theorem_11 (S : Set ℕ+) (hS : P1 (numLang S)) :
    ∃ (T : SimType) (σ : T.L.Sentence), IsCategorical T σ ∧ spectrumOf T σ = S := by sorry

end FaginSpectra
