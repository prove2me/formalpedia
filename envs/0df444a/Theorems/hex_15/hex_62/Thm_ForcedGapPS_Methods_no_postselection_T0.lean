-- Prove2me | Theorems.hex_15.hex_62.Thm_ForcedGapPS_Methods_no_postselection_T0
-- name    : ForcedGapPS.Methods.no_postselection_T0
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:05.384564+00:00
-- url     : https://prove2.me/theorems/156287f9-755f-5231-a189-8ac857eff387
-- title:
--   Methods, Forced gap post-selection (PDF 3) — no post-selection at $T=0$
-- statement:
--   For every decoder (that returns a valid correction or gives up), every decoding problem $(H,A,p)$ and every syndrome $\sigma$, Forced Gap $(0)$ does not reject the instance; equivalently $\text{Gap}\ge0$ always. In particular erasures are accepted at $T=0$.
--
--   Differences from the source:
--   - reading: "and erasure events are considered logical errors" → not stated; reason: this clause fixes how accepted erasures are counted in the logical error rate of the numerics (Figs. 2-3); it is not a property of the strategy. The formal content, that erasures are accepted at T = 0, is covered
--   - reading: Gap = log P[λ^(0)] − log P[λ^(1)] (Eq. (4)) when |Λ| ≥ 2, undefined if P[λ^(0)] = P[λ^(1)] = 0 → Gap = 0 when |Λ| ≥ 2 and P[λ^(0)] = 0 (hence P[λ^(1)] = 0); reason: the paper does not cover this case; the two top classes then tie, and footnote 4 assigns Gap = 0 to ties
--   - encoding: Gap ∈ ℝ ∪ {∞}, log of a likelihood → Gap ∈ EReal; class likelihoods in [0, ∞] (ENNReal) with log 0 = −∞, so Gap = +∞ when P[λ^(1)] = 0 < P[λ^(0)]; T ∈ ℝ with 0 ≤ T, compared in EReal; reason: Lean convention; the same values wherever the paper's expression is defined
--   - encoding: a decoder that operates on arbitrary decoding instances (H, A, p, σ) and either returns a valid correction or gives up → a structure Decoder N K: a function from instances with N faults and K observables (any number of detectors) to Option (𝔽₂^N), with the hypothesis that a returned e satisfies H·e = σ; the statement quantifies over every such decoder; reason: the runs used by the strategy all have N faults and K observables; one correction per run, as in the Methods
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Forced gap post-selection, PDF 3 (no post-selection at T = 0)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Forced gap post-selection (arXiv:2605.20346v2, PDF 3): there is no post-selection when
`T = 0`. For every decoder, decoding problem and syndrome, Forced Gap (0) does not reject. -/
theorem no_postselection_T0 {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) : ¬ dec.Rejects D σ 0 := by sorry

end ForcedGapPS.Methods
