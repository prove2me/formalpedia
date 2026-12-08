-- Prove2me | Theorems.hex_3c.hex_9e.Thm_FaginSpectra_theorem_6
-- name    : FaginSpectra.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:23.750923+00:00
-- url     : https://prove2.me/theorems/3c9e5eb2-2385-54c4-a56b-1fb1779ce85a
-- title:
--   Theorem 6 (corrected: NP with time $(l+1)^k$): generalized spectra are the NP classes, spectra the NP₁ sets
-- statement:
--   Let $S=\{P_1,\dots,P_r\}$ be a finite similarity type of predicate symbols ($P_i$ of degree $m_i\ge1$) and let $\mathrm A\subseteq\mathrm{Fin}(S)$ be closed under isomorphism. (1) If $S\ne\varnothing$, then $\mathrm A$ is an $S$-spectrum iff $E(\mathrm A)\in\mathrm{NP}$. (2) If $S=\varnothing$, then $\mathrm A$ is a spectrum iff $E(\mathrm A)\in\mathrm{NP}_1$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - reading: S a finite similarity type which contains only predicate symbols P₁, …, P_r in some fixed order (p. 52) → relType r deg hdeg graph hgraph: predicate symbols indexed by Fin r in that order, degrees ≥ 1, those with graph i graph predicate symbols (degree 2); S ≠ ∅ is r ≠ 0, S = ∅ is r = 0; reason: graph predicate symbols (p. 47) are predicate symbols; taking graph := False gives the types without them
--   - encoding: universe {1, …, n} in e(𝔄) and E(A) → Fin n, the element i standing for i + 1; reason: Lean convention; the lexicographic order of tuples is unchanged
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 6, p. 53 (PDF 12)

import Definitions.hex_99.hex_ae.Def_FaginSpectra_Encoding
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 6 (p. 53, PDF 12). Let `S = {P₁, …, P_r}` be a finite similarity type of predicate
symbols (`P_i` of degree `deg i ≥ 1`, graph symbols allowed) and `A ⊆ Fin(S)` closed under
isomorphism. (1) If `S ≠ ∅`, `A` is an `S`-spectrum iff `E(A) ∈ NP`. (2) If `S = ∅`, `A` is a
spectrum iff `E(A) ∈ NP₁`. -/
theorem theorem_6 (r : ℕ) (deg : Fin r → ℕ) (hdeg : ∀ i, 1 ≤ deg i) (graph : Fin r → Prop)
    (hgraph : ∀ i, graph i → deg i = 2) (A : Set (FinStr (relType r deg hdeg graph hgraph)))
    (hA : IsoClosed A) :
    (r ≠ 0 → (IsSSpectrum A ↔ NP (EncSet A))) ∧
    (r = 0 → (IsSSpectrum A ↔ NP1 (EncSet A))) := by sorry

end FaginSpectra
