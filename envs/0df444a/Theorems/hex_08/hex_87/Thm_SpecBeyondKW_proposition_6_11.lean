-- Prove2me | Theorems.hex_08.hex_87.Thm_SpecBeyondKW_proposition_6_11
-- name    : SpecBeyondKW.proposition_6_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:00.957171+00:00
-- url     : https://prove2.me/theorems/0887b193-d7cc-51e1-8b08-3123cc1d3bf2
-- title:
--   Proposition 6.11 — Bures χ² tomography of rank-r states with O(√(rd³)/ε) copies
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a rank-$r$ mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. Form $\tilde\rho_{\chi^2}=\Pi\hat\rho\Pi+\eta_1\Pi+\eta_2\bar\Pi$ with $\eta_1=2d/n$ and $\eta_2=\Theta(\sqrt{rd}/n)$. Then, conditioned on the relative error bound holding, $D_{\chi^2}(\rho\|\tilde\rho_{\chi^2})\le O(rd/n)+O(\sqrt{rd^3}/n)$. Thus, with high constant probability, for $n=O(\sqrt{rd^3}/\varepsilon)$, $D_{\chi^2}(\rho\|\tilde\rho_{\chi^2})\le\varepsilon$.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS), "conditioned on the relative error bound" with the constant C of Theorem 4.8 → any Hermitian matrix ρ̂ with ρ̂ ⪰ −(d/n)I with RelErr C n ρ ρ̂, for every constant C; reason: the proof uses only these properties; every output of Mix(A_GPS) on the event of Theorem 4.8 has them (C = 432)
--   - reading: ρ̂_{≤k} / the projector onto the top k eigenvectors, "ties settled arbitrarily" (p. 15) → the claim holds for every ordered orthonormal eigenbasis v (inside the probability event); reason: the proofs hold for every tie-breaking
--   - generalization: ρ of rank r → rank ρ ≤ r, 1 ≤ r ≤ d; reason: the proof only uses α_{r+1} = 0; rank exactly r is a special case
--   - generalization: full-rank purification (s = d) in the probability clause → any purification dimension s with rank ρ ≤ s ≤ d; reason: the proof uses ρ̂ ⪰ −(s/n)I ⪰ −(d/n)I and Theorem 4.8; s = d is a special case
--   - reading: η₂ = Θ(√(rd)/n); O(·) bounds → for fixed c₁, c₂ > 0 and every η₂ ∈ [c₁√(rd)/n, c₂√(rd)/n]: ∀ C ≥ 1 ∃ K (depending on C, c₁, c₂) in the conditional clause; ∃ C₀ (depending on c₁, c₂) in the probability clause; reason: Eq. (57) uses η₂ ≤ c₂√(rd)/n and Eq. (59) uses η₂ ≥ c₁√(rd)/n
--   - reading: Π the projector "onto the support of ρ̂_{≤r}" → Π = Σ_{i ≤ r} |vᵢ⟩⟨vᵢ| (top r eigenvectors of ρ̂, rank r); reason: the proof sets α̃ᵢ = α̂ᵢ + η₁ for all i ≤ r, i.e. Π has rank r even if some of the top r eigenvalues vanish
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: n copies → 0 < n (the probability clause has n ≥ C₀√(rd³)/ε > 0); reason: the estimator divides by n
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 6.11, p. 54 (PDF 54)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 6.11**, arXiv:2607.27117v1, p. 54. Fix constants `0 < c₁` and `c₂` for `η₂ = Θ(√(rd)/n)`
(`c₁ √(rd)/n ≤ η₂ ≤ c₂ √(rd)/n`) and `η₁ = 2d/n`. Let `ρ ∈ ℂ^{d×d}` be a mixed state of rank at most
`r` (`1 ≤ r ≤ d`), `v` an ordered eigenbasis of `ρ̂`, `Π` the projector onto its top `r`
eigenvectors and `ρ̃_χ² = Πρ̂Π + η₁ Π + η₂ (I − Π)` (Eq. (54)).
(1) For every `C ≥ 1` there is `K > 0` (depending on `C, c₁, c₂`) such that, for every Hermitian `ρ̂`
with `ρ̂ ⪰ −(d/n) I` (true for every output of `Mix(A_GPS)`, Section 6.3) conditioned on the relative
error bound with constant `C`, `D_χ²(ρ‖ρ̃_χ²) ≤ K·rd/n + K·√(rd³)/n`.
(2) Thus there is `C₀ > 0` (depending on `c₁, c₂`) such that, with `ρ̂` the output of `Mix(A_GPS)` on
`n ≥ C₀ √(rd³)/ε` copies (purifying into `ℂ^d ⊗ ℂ^s` for any `rank ρ ≤ s ≤ d`; the paper uses the
full-rank purification `s = d`), `ε > 0`, with probability at least `0.99`,
`D_χ²(ρ‖ρ̃_χ²) ≤ ε` (for every ordered eigenbasis of `ρ̂`). -/
theorem proposition_6_11 (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧
      ∀ (d n r : ℕ) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (η₂ : ℝ),
        0 < n → QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r → 1 ≤ r → r ≤ d →
        ρhat.IsHermitian →
        (ρhat + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef →
        RelErr C n ρ ρhat → IsOrderedEigenbasis ρhat v →
        c₁ * Real.sqrt (r * d) / n ≤ η₂ → η₂ ≤ c₂ * Real.sqrt (r * d) / n →
        chiSq ρ (rhoTildeChi2 ρhat v r (2 * d / n) η₂) ≤
          ENNReal.ofReal (K * (r * d / n) + K * Real.sqrt (r * (d : ℝ) ^ 3) / n)) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (d r s n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ₀ : Fin d × Fin s → ℂ) (η₂ ε : ℝ),
        QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r → 1 ≤ r → r ≤ d → s ≤ d →
        IsPurification ρ ψ₀ → 0 < ε → C₀ * Real.sqrt (r * (d : ℝ) ^ 3) / ε ≤ n →
        c₁ * Real.sqrt (r * d) / n ≤ η₂ → η₂ ≤ c₂ * Real.sqrt (r * d) / n →
        mixJoint d s n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
          chiSq ρ (rhoTildeChi2 (mixEst n p.2) v r (2 * d / n) η₂) ≤ ENNReal.ofReal ε} ≥
          ENNReal.ofReal 0.99) := by sorry

end SpecBeyondKW
