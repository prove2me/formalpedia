-- Prove2me | Theorems.hex_17.hex_70.Thm_SpecBeyondKW_proposition_6_5
-- name    : SpecBeyondKW.proposition_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:56.080397+00:00
-- url     : https://prove2.me/theorems/1770629a-0922-52b1-bcc5-6aa2cb0129b8
-- title:
--   Proposition 6.5 — Bures-distance PCA with ρ̃ = ρ̂ + (2d/n)I
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state with eigenvalues $\alpha_1\ge\dots\ge\alpha_d$ and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$; form $\tilde\rho=\hat\rho+\frac{2d}{n}I_d$. Then with probability at least $0.99$,
--   $$D_B(\rho,\tilde\rho_{\le k})\le\sqrt{\alpha_{k+1}+\dots+\alpha_d}+O(\sqrt{kd/n}).$$
--   Thus, with $n=O(kd/\varepsilon^2)$ copies, $\tilde\rho_{\le k}$ is a rank-$k$ approximation to $\rho$ with Bures PCA error $\varepsilon$ (Definition 6.4), with high probability.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
--   - reading: ρ̂_{≤k} / the projector onto the top k eigenvectors, "ties settled arbitrarily" (p. 15) → the claim holds for every ordered orthonormal eigenbasis v (inside the probability event); reason: the proofs hold for every tie-breaking
--   - encoding: α_{k+1} + ⋯ + α_d (sorted eigenvalues of ρ) → Σ_{i ≥ k} spec ρ i (0-indexed); reason: spec is the sorted spectrum, index i is the paper’s i + 1
--   - encoding: O(√(kd/n)); "n = O(kd/ε²)"; "with high probability" → ∃ K > 0 absolute; ∃ C₀ > 0 absolute with n ≥ C₀kd/ε²; probability ≥ 0.99; reason: absolute constants quantified first; k ∈ [d]; "high probability" is 0.99 (Section 3.1)
--   - encoding: "PSD rank-k matrix" (Definition 6.4) → ρ̃_{≤k} PSD and of rank exactly k, inside the event; reason: Definition 6.4’s requirements on the approximation
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 6.5, p. 49 (PDF 49)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 6.5**, arXiv:2607.27117v1, p. 49. (1) There is an absolute constant `K > 0` such that for every
mixed state `ρ ∈ ℂ^{d×d}` with sorted eigenvalues `α₁ ≥ ⋯ ≥ α_d` and every `k ∈ [d]`, where `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`).
and `ρ̃ = ρ̂ + (2d/n) I` (Eq. (47)), with probability at least `0.99`,
`D_B(ρ, ρ̃_{≤k}) ≤ √(α_{k+1} + ⋯ + α_d) + K √(kd/n)` for every choice of `ρ̃_{≤k}` (any ordered
eigenbasis of `ρ̂`, which is one of `ρ̃`). (2) Thus there is an absolute `C₀ > 0` such that with
`n ≥ C₀ kd/ε²` copies, `ε > 0`, with probability at least `0.99`, `ρ̃_{≤k}` is a PSD rank-`k`
approximation to `ρ` with Bures PCA error `ε` (Definition 6.4):
`D_B(ρ, ρ̃_{≤k}) ≤ √(α_{k+1} + ⋯ + α_d) + ε`. -/
theorem proposition_6_5 :
    (∃ K : ℝ, 0 < K ∧ ∀ (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        buresDist ρ (topPart (rhoTilde n (mixEst n p.2)) v k) ≤
          Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i) + K * Real.sqrt (k * d / n)} ≥
        ENNReal.ofReal 0.99) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d r n : ℕ) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      ∀ ε : ℝ, 0 < ε → C₀ * k * d / ε ^ 2 ≤ n →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        (topPart (rhoTilde n (mixEst n p.2)) v k).PosSemidef ∧
          (topPart (rhoTilde n (mixEst n p.2)) v k).rank = k ∧
          buresDist ρ (topPart (rhoTilde n (mixEst n p.2)) v k) ≤
            Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i) + ε} ≥
        ENNReal.ofReal 0.99) := by sorry

end SpecBeyondKW
