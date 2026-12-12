-- Prove2me | Theorems.hex_17.hex_39.Thm_HiddenCodeSampling_lemma_C_1
-- name    : HiddenCodeSampling.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:34.662379+00:00
-- url     : https://prove2.me/theorems/17393157-6193-5441-bc04-2ebf5c755246
-- title:
--   Lemma C.1 — threshold for logarithmic face blocks: retained logical error $\le n^{-a}$
-- statement:
--   There is a constant $\eta_0>0$ with the following property. For every $a>0$ there is $C_0$ such that for every $C\ge C_0$, every $L\times L$ square torus ($L\ge3$, $n=2L^2$), every family of pairwise disjoint retained face blocks each containing at least $C\log n$ faces, every tie rule of the block decoder, and all rotation angles with $|\alpha_p|\le\eta_0$ and $|\theta_{pq}|\le\eta_0$,
--
--   $$
--   \Pr_{x\sim P_{\mathrm{coh}}}\big[\text{some retained block has a logical error}\big]\ \le\ n^{-a}.
--   $$
--
--   Here $P_{\mathrm{coh}}$ is the honest output law of the coherent circuit, and the block decoder chooses between the observed face pattern of the block and its complement the one with fewer $1$'s. The lemma is the constant decoding threshold of Section 4.3.1: below $\eta_0$ honest samples pass PeakVerification with high probability.
--
--   Differences from the source:
--   - generalization: blocks of faces with pair checks chosen by the experimentalist so that the face bits of a block are determined by the syndrome up to global complement → any family of pairwise disjoint sets of faces; reason: the decoder and the logical error depend on a block only through its set of faces; the paper's blocks are among these
--   - reading: the decoder 'chooses the face-bit pattern consistent with the syndrome that has the fewest 1's, breaking ties by a fixed rule, and returns its logical bit' → the lighter of the observed pattern $y_B$ and its complement, any tie rule; a logical error is the choice of the complement; reason: the syndrome determines exactly the pair $\{y_B,\bar y_B\}$, and the two candidates differ at the designated face
--   - reading: 'for any fixed a > 0 and sufficiently large constant C' → $\exists\eta_0>0\ \forall a>0\ \exists C_0\ \forall C\ge C_0$; reason: $\eta_0$ does not depend on $a$ (the proof fixes it by $2^{2c_0}\eta^{1/4}\le1/2$)
--   - reading: 'all physical rotation angles have absolute value at most η₀' → $|\alpha_p|\le\eta_0$ on every qubit and $|\theta_{pq}|\le\eta_0$ on every gate pair; reason: these are the physical angles of the circuit
--   - encoding: $\log n$ → the natural logarithm; reason: the base only rescales $C$
--   - reading: the square torus as a simple graph → $L\ge3$; reason: Section 2.2
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Appendix C, p. 40 (PDF 40), Lemma C.1, Eq. (81)-(83); Sections 4.1.2 and 4.3.1, pp. 15-18

import Mathlib
import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise

namespace HiddenCodeSampling

/-- **Lemma C.1** (arXiv:2510.05262v2, Appendix C, p. 40). There is `η₀ > 0` such that for every
`a > 0` there is `C₀` with the following property for every `C ≥ C₀`: on every `L × L` square torus
(`L ≥ 3`, `n = 2L²`), for every family of pairwise disjoint retained face blocks, each of at least
`C log n` faces, every tie rule of the block decoder, and all rotation angles with
`|α_p| ≤ η₀` and `|θ_pq| ≤ η₀`, the probability under the honest coherent output law that some
retained block has a logical error is at most `n^{−a}`. -/
theorem lemma_C_1 :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ a : ℝ, 0 < a → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
      ∀ L : ℕ, 3 ≤ L →
        ∀ blocks : Finset (Finset (TVertex L)),
          (blocks : Set (Finset (TVertex L))).PairwiseDisjoint id →
          (∀ B ∈ blocks, C * Real.log (2 * (L : ℝ) ^ 2) ≤ (B.card : ℝ)) →
          ∀ tie : Finset (TVertex L) → (TVertex L → ZMod 2) → TVertex L → ZMod 2,
            (∀ B ∈ blocks, IsTieRule B (tie B)) →
          ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ),
            (∀ p, |α p| ≤ η₀) → (∀ s ∈ gatePairs L, |θ s| ≤ η₀) →
            ∑ x, coherentLaw α θ x * ind (∃ B ∈ blocks, BlockLogicalError B (tie B) (faceBits x))
              ≤ (2 * (L : ℝ) ^ 2) ^ (-a) := by sorry

end HiddenCodeSampling
