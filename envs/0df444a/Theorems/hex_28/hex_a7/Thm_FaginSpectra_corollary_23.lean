-- Prove2me | Theorems.hex_28.hex_a7.Thm_FaginSpectra_corollary_23
-- name    : FaginSpectra.corollary_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:26.518303+00:00
-- url     : https://prove2.me/theorems/28a725a5-546b-5f90-bc18-83fb0d7da4d4
-- title:
--   Corollary 23 (corrected: Π₁ time and length bounds): an NP₁-complete set in BIN whose complement is a spectrum iff every spectrum's is
-- statement:
--   There is an $\mathrm{NP}_1$-complete set $A$ in BIN; for this spectrum $A$, $\mathbb Z^+\setminus A$ is a spectrum iff the complement of every spectrum is a spectrum.
--
--   Differences from the source:
--   - correction: Π₁: computable by a one-tape deterministic Turing machine in exponential time (l ↦ 2^{kl}), with len(f(w)) ≤ c · len(w) for each w in the domain of f → time l ↦ 2^{k(l+1)}, with len(f(w)) ≤ c · (len(w) + 1); reason: boundary convention: the printed length bound forces f(Λ) = Λ, so Σ* ∈ NP₁ has no ∝₁-reduction to a set of binary numerals and Theorem 21(2) and Corollary 23 fail as printed; the printed time 2^{k·0} = 1 step at Λ still forces len f(Λ) ≤ 1, and no one-digit numeral is in UNIV₁, so the time bound is also repaired; for nonempty w both repaired bounds are the printed ones up to doubling c and k (DISPROOF.md)
--   - reading: 'it is clear how to modify our definitions to get the usual notion of a function f computable by a deterministic one-tape Turing machine' (p. 51) → M computes the value v at w within t steps: from w̄ it enters q_A within t steps with tape contents v (through an injective map of output symbols into Γ ∖ {B}) followed only by non-output symbols; reason: the page does not fix the output convention; a machine of Section 3 cannot print blanks, so squares it erases must carry a non-output symbol
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Corollary 23, p. 66 (PDF 25)

import Definitions.hex_5a.hex_98.Def_FaginSpectra_BIN
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Corollary 23 (p. 66, PDF 25). There is an `NP₁`-complete set `A` in `BIN`; for it, `Ã` is a
spectrum iff the complement of every spectrum is a spectrum. -/
theorem corollary_23 :
    ∃ A ∈ BIN, NP1Complete (numLang A) ∧ (IsSpectrum Aᶜ ↔ SpecClosedCompl) := by sorry

end FaginSpectra
