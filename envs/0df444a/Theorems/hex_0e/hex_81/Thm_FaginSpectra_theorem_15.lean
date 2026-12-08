-- Prove2me | Theorems.hex_0e.hex_81.Thm_FaginSpectra_theorem_15
-- name    : FaginSpectra.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:57.065333+00:00
-- url     : https://prove2.me/theorems/0e819e76-e196-5480-a4c2-ad38aa103b41
-- title:
--   Theorem 15 (corrected: P, NP, Π, Π₁ boundary conventions): consequences of NP- and NP₁-completeness
-- statement:
--   Let $A$ be $\mathrm{NP}$-complete. Then (1) $\mathrm{NP}=\mathrm P$ iff $A\in\mathrm P$; (2) $\mathrm{NP}$ is closed under complement iff $\tilde A\in\mathrm{NP}$. Let $A$ be $\mathrm{NP}_1$-complete. Then (1) $\mathrm{NP}_1=\mathrm P_1$ iff $A\in\mathrm P_1$; (2) $\mathrm{NP}_1$ is closed under complement iff $\tilde A\in\mathrm{NP}_1$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - correction: Π: functions computable by a one-tape deterministic Turing machine in polynomial time (l ↦ l^k) → polynomial time l ↦ (l + 2)^k; reason: boundary convention: with l^k the value at the empty word is computed in 0 steps, which forces f(Λ) = Λ; then Σ* (in NP through a machine with q₀ = q_A) has no ∝-reduction to a set of binary numerals or to REAL, and Theorems 21(1) and 36 fail as printed; the bound (l + 1)^k still allows one step at Λ (len f(Λ) ≤ 1), and no one-digit numeral is in UNIV and no word of length ≤ 1 is in REAL, so the bound is (l + 2)^k, which allows any fixed value at Λ; (l + 2)^k ≤ l^{2k} for l ≥ 2, so Π agrees with the printed class on inputs of length ≥ 2 up to the choice of k (DISPROOF.md)
--   - correction: Π₁: computable by a one-tape deterministic Turing machine in exponential time (l ↦ 2^{kl}), with len(f(w)) ≤ c · len(w) for each w in the domain of f → time l ↦ 2^{k(l+1)}, with len(f(w)) ≤ c · (len(w) + 1); reason: boundary convention: the printed length bound forces f(Λ) = Λ, so Σ* ∈ NP₁ has no ∝₁-reduction to a set of binary numerals and Theorem 21(2) and Corollary 23 fail as printed; the printed time 2^{k·0} = 1 step at Λ still forces len f(Λ) ≤ 1, and no one-digit numeral is in UNIV₁, so the time bound is also repaired; for nonempty w both repaired bounds are the printed ones up to doubling c and k (DISPROOF.md)
--   - reading: 'it is clear how to modify our definitions to get the usual notion of a function f computable by a deterministic one-tape Turing machine' (p. 51) → M computes the value v at w within t steps: from w̄ it enters q_A within t steps with tape contents v (through an injective map of output symbols into Γ ∖ {B}) followed only by non-output symbols; reason: the page does not fix the output convention; a machine of Section 3 cannot print blanks, so squares it erases must carry a non-output symbol
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 15, p. 63 (PDF 22)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 15 (p. 63, PDF 22). Let `A` be `NP`-complete. Then (1) `NP = P` iff `A ∈ P`; (2) `NP`
is closed under complement iff `Ã ∈ NP`. Let `A` be `NP₁`-complete. Then (1) `NP₁ = P₁` iff
`A ∈ P₁`; (2) `NP₁` is closed under complement iff `Ã ∈ NP₁`. -/
theorem theorem_15 :
    (∀ (α : Type) [Finite α] (A : Set (List α)), NPComplete A →
      ((NPeqP ↔ P A) ∧ (NPClosedCompl ↔ NP Aᶜ))) ∧
    (∀ (α : Type) [Finite α] (A : Set (List α)), NP1Complete A →
      ((NP1eqP1 ↔ P1 A) ∧ (NP1ClosedCompl ↔ NP1 Aᶜ))) := by sorry

end FaginSpectra
