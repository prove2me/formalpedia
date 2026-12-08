-- Prove2me | Theorems.hex_38.hex_a3.Thm_FaginSpectra_corollary_12
-- name    : FaginSpectra.corollary_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:59.358921+00:00
-- url     : https://prove2.me/theorems/38a327ac-0b2f-56b0-ab68-b4233c37cb9a
-- title:
--   Corollary 12: if $\mathrm{NP}_1=\mathrm P_1$, each spectrum is the spectrum of a categorical sentence
-- statement:
--   If $\mathrm{NP}_1=\mathrm P_1$, then every spectrum is the spectrum of a categorical first-order sentence.
--
--   Differences from the source:
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Corollary 12, p. 60 (PDF 19)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes

set_option autoImplicit false

namespace FaginSpectra

/-- Corollary 12 (p. 60, PDF 19). If `NP₁ = P₁`, then each spectrum is the spectrum of a
categorical sentence. -/
theorem corollary_12 (h : NP1eqP1) (S : Set ℕ+) (hS : IsSpectrum S) :
    ∃ (T : SimType) (σ : T.L.Sentence), IsCategorical T σ ∧ spectrumOf T σ = S := by sorry

end FaginSpectra
