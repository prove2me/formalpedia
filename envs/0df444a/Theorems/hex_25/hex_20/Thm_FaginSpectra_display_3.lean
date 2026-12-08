-- Prove2me | Theorems.hex_25.hex_20.Thm_FaginSpectra_display_3
-- name    : FaginSpectra.display_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:54.922755+00:00
-- url     : https://prove2.me/theorems/25208e04-1928-5281-bc89-f690bc64b5ca
-- title:
--   Display (3) (corrected: NP with time $(l+1)^k$): (generalized) spectra closed under complement iff NP₁ (NP) is
-- statement:
--   The class of spectra is closed under complement iff $\mathrm{NP}_1$ is closed under complement, and the class of generalized spectra is closed under complement iff $\mathrm{NP}$ is closed under complement.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Display (3), Section 4 (PDF 17), p. 58 (PDF 17)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes

set_option autoImplicit false

namespace FaginSpectra

/-- Display (3), Section 4 (p. 58, PDF 17). The class of spectra is closed under complement iff
`NP₁` is closed under complement, and the class of generalized spectra is closed under
complement iff `NP` is closed under complement. -/
theorem display_3 :
    (SpecClosedCompl ↔ NP1ClosedCompl) ∧ (GenSpecClosedCompl ↔ NPClosedCompl) := by sorry

end FaginSpectra
