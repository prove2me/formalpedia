-- Prove2me | Theorems.hex_07.hex_f4.Thm_DupuisDecoupling_Coding_theorem_3_15
-- name    : DupuisDecoupling.Coding.theorem_3_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:48.849436+00:00
-- url     : https://prove2.me/theorems/07f4244d-ffae-50c6-b6d9-04750ff25179
-- title:
--   Theorem 3.15: $(Q,E)$ achievable if $Q+E<H(A)_\sigma$, $Q-E<I(A\rangle C)_{\mathcal N(\sigma)}$; $Q<\frac12I(A;C)_{\mathcal N(\sigma)}$ achievable with entanglement assistance
-- statement:
--   Let $\mathcal N^{A'\to C}$ be a quantum channel and $\sigma^{AA'}$ a pure state with $A'\cong A$. Then
--
--   1. every rate pair $(Q,E)$, $Q,E\ge0$, with $Q+E<H(A)_\sigma$ and $Q-E<I(A\rangle C)_{\mathcal N(\sigma)}$ is achievable for quantum transmission with rate-limited entanglement assistance through $\mathcal N$ (p. 51);
--   2. every rate $Q\ge0$ with $Q<\frac12I(A;C)_{\mathcal N(\sigma)}$ is achievable for entanglement-assisted transmission (some $E\ge0$).
--
--   Entropies are in bits; $\mathcal N(\sigma)=(\mathbb I^A\otimes\mathcal N)(\sigma)$.
--
--   Differences from the source:
--   - encoding: a quantum channel N^{A′→C} and N(σ) = (𝕀^A ⊗ N)(σ^{AA′}) → a Kraus family N : WildeQIT.QChannel a' c and onSecond N.apply (ketbra s); reason: Choi-Kraus: Kraus families are exactly the CPTP maps; onSecond applies N to the A′ blocks
--   - encoding: pure state σ^{AA′} with A′ ≅ A → σ = |s⟩⟨s| for a unit vector s on a × a', Fintype.card a' = Fintype.card a; reason: a pure state is the projector onto a unit vector; isomorphic systems are systems of equal dimension
--   - reading: encoding and decoding superoperators of a code (Definitions 2.16, p. 51) → encoders and decoders are channels (CPTP, WildeQIT.QChannel); reason: the proof of Theorem 3.15 produces an isometric encoder and a CPTP decoder (pp. 52-53); with merely CP (trace non-increasing) decoders the criterion admits post-selection: the erasure channel with erasure probability p > 1/2 composed with Y ↦ (1−p)⁻¹PYP is exactly the identity, although its quantum capacity is 0. CPTP codes are the standard notion, and achievability with CPTP codes implies achievability with CP codes
--   - encoding: systems of dimension 2^{nR} (2^{nQ}, 2^{nE}) → dimension ⌊2^{nR}⌋ (codeDim n R); reason: 2^{nR} is not an integer in general; ⌊2^{nR}⌋ ≥ 1 for R ≥ 0 and has the same exponential rate, so every rate statement is unchanged
--   - encoding: rate pairs (Q, E) (systems of dimensions 2^{nQ} and 2^{nE}) → hypotheses 0 ≤ Q and 0 ≤ E (0 ≤ Q in the corollary); reason: rates of systems of dimension 2^{nQ}, 2^{nE} are nonnegative; p. 51 requires E ⩾ 0 explicitly; excludes only meaningless negative rates
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.15, p. 52

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy
import Definitions.hex_38.hex_ce.Def_DupuisDecoupling_Coding_Codes

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Theorem 3.15, p. 52 (PDF 64); achievability as defined on p. 51 (PDF 63).

"Theorem 3.15. For any quantum channel N^{A′→C}, any pure state σ^{AA′} with A′ ≅ A, the rate pair
(Q, E) is achievable for quantum transmission with rate-limited entanglement assistance through N
if Q + E < H(A)_σ and Q − E < I(A⟩C)_{N(σ)}. As a corollary, if we do not limit the rate of
entanglement assistance, Q < ½ I(A; C)_{N(σ)} is achievable."

`σ^{AA′} = |s⟩⟨s|` for a unit vector `s` on `A ⊗ A′`, `|A| = |A′|`; `N(σ) = (𝕀^A ⊗ N)(σ)` on
`A ⊗ C`. Entropies in bits. Rates are nonnegative (`M_n`, `Ã_n` are `2^{nQ}`- and
`2^{nE}`-dimensional systems). Both clauses are stated.
-/

open Matrix

namespace DupuisDecoupling.Coding

/-- **Theorem 3.15.** For a channel `N : A′ → C` and a pure `σ^{AA′}` with `|A′| = |A|`:
(1) every `(Q, E)` with `Q, E ⩾ 0`, `Q + E < H(A)_σ` and `Q − E < I(A⟩C)_{N(σ)}` is achievable
with rate-limited entanglement assistance; (2) every `Q ⩾ 0` with `Q < ½ I(A;C)_{N(σ)}` is
achievable for entanglement-assisted transmission. -/
theorem theorem_3_15 {a a' c : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype c] [DecidableEq c] (N : WildeQIT.QChannel a' c) (s : a × a' → ℂ) (hs : IsUnitVec s)
    (hdim : Fintype.card a' = Fintype.card a) :
    (∀ Q E : ℝ, 0 ≤ Q → 0 ≤ E →
        Q + E < QAlgorithms.vnEntropy (WildeQIT.partialTraceRight (ketbra s)) →
        Q - E < coherentInfo (onSecond N.apply (ketbra s)) →
        IsAchievablePair N Q E) ∧
      (∀ Q : ℝ, 0 ≤ Q → Q < mutualInfo (onSecond N.apply (ketbra s)) / 2 →
        IsAchievableEARate N Q) := by sorry

end DupuisDecoupling.Coding
