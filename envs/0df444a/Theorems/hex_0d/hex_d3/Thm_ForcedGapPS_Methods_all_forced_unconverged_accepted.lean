-- Prove2me | Theorems.hex_0d.hex_d3.Thm_ForcedGapPS_Methods_all_forced_unconverged_accepted
-- name    : ForcedGapPS.Methods.all_forced_unconverged_accepted
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:04.908563+00:00
-- url     : https://prove2.me/theorems/0dd377f9-6cf2-544e-8dae-2dbc2b879f89
-- title:
--   Methods, Forced gap post-selection (PDF 3) — non-erasures with all forced runs un-converged are accepted
-- statement:
--   For every decoder, decoding problem $(H,A,p)$ and syndrome $\sigma$: if the baseline run converged to $e^{(0)}$ and all $K$ forced runs are un-converged, then $\Lambda$ has exactly one element, $\text{Gap}=\infty$, and Forced Gap $(T)$ accepts the instance for every threshold $T\ge0$.
--
--   Differences from the source:
--   - encoding: Gap ∈ ℝ ∪ {∞}, log of a likelihood → Gap ∈ EReal; class likelihoods in [0, ∞] (ENNReal) with log 0 = −∞, so Gap = +∞ when P[λ^(1)] = 0 < P[λ^(0)]; T ∈ ℝ with 0 ≤ T, compared in EReal; reason: Lean convention; the same values wherever the paper's expression is defined
--   - encoding: a decoder that operates on arbitrary decoding instances (H, A, p, σ) and either returns a valid correction or gives up → a structure Decoder N K: a function from instances with N faults and K observables (any number of detectors) to Option (𝔽₂^N), with the hypothesis that a returned e satisfies H·e = σ; the statement quantifies over every such decoder; reason: the runs used by the strategy all have N faults and K observables; one correction per run, as in the Methods
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Forced gap post-selection, PDF 3 (all forced runs un-converged: Gap = ∞, accepted)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Forced gap post-selection (arXiv:2605.20346v2, PDF 3): non-erasure instances where all
forced runs were un-converged are always accepted. If the baseline run converged to `e^(0)` and
every forced run is un-converged, then `Λ` has exactly one element, `Gap = ∞`, and Forced Gap (T)
accepts for every threshold `T ≥ 0`. -/
theorem all_forced_unconverged_accepted {M N K : ℕ} (dec : Decoder N K)
    (D : DecodingProblem M N K) (σ : Fin M → ZMod 2) (e0 : Fin N → ZMod 2)
    (h0 : dec.baseline D σ = some e0) (hforced : ∀ i : Fin K, dec.forcedRun D σ e0 i = none) :
    (dec.classes D σ).card = 1 ∧ dec.gap D σ = ⊤ ∧
      ∀ T : ℝ, 0 ≤ T → ¬ dec.Rejects D σ T := by sorry

end ForcedGapPS.Methods
