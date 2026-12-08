-- Prove2me | Theorems.hex_28.hex_94.Thm_OneShotDecoupling_lemma_B_2
-- name    : OneShotDecoupling.lemma_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:02.185028+00:00
-- url     : https://prove2.me/theorems/28946b2a-8b2a-56e7-a0ac-a05f71ba27ce
-- title:
--   Lemma B.2 — $\rho_{ABC}\le Z_{AB}\otimes\mathbb 1_C$ with $\operatorname{Tr}[Z_{AB}\sigma_B]=2^{H_{\max}(A|B)_{\rho|\sigma}}$
-- statement:
--   Let $\rho_{ABC}\in\mathcal S_\le(\mathcal H_{ABC})$ be pure. For any full-rank $\sigma_B\in\mathcal S_=(\mathcal H_B)$, $\rho_{ABC}\le Z_{AB}\otimes\mathbb 1_C$ (154), where $Z_{AB}=2^{\frac12H_{\max}(A|B)_{\rho|\sigma}}\,\sigma_B^{-1/2}\sqrt{\sigma_B^{1/2}\rho_{AB}\sigma_B^{1/2}}\,\sigma_B^{-1/2}$. Furthermore $\operatorname{Tr}[Z_{AB}\sigma_B]=2^{H_{\max}(A|B)_{\rho|\sigma}}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: pure ρ_ABC ∈ S_≤ → ρ_ABC = |ψ⟩⟨ψ| with Tr ≤ 1; reason: a pure subnormalized operator is a rank-≤1 projector times its trace; same instances
--   - reading: σ_B^{±1/2} in Z_AB and Tr[Z_AB σ_B] → 𝟙_A ⊗ σ_B^{±1/2} and Tr[Z_AB(𝟙_A ⊗ σ_B)]; reason: operators on a factor act as M_B ⊗ 𝟙 on larger spaces (p. 5); notation only
--   - encoding: the real numbers 2^{½H_max(A|B)_{ρ|σ}} and 2^{H_max(A|B)_{ρ|σ}} → (LeftoverQKD.twoPow h).toReal; reason: H_max(A|B)_{ρ|σ} < +∞, so twoPow is finite; it is 0 exactly when ρ = 0 (H_max = −∞), as 2^{−∞} = 0 requires
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma B.2, p. 35

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma B.2**, p. 35, (154). Let `ρ_ABC ∈ S_≤(H_ABC)` be pure (`ρ_ABC = |ψ⟩⟨ψ|`). For any
full-rank `σ_B ∈ S_=(H_B)`, `ρ_ABC ≤ Z_AB ⊗ 𝟙_C` with
`Z_AB = 2^{½H_max(A|B)_{ρ|σ}} · σ_B^{−1/2} √(σ_B^{1/2} ρ_AB σ_B^{1/2}) σ_B^{−1/2}`
(`σ_B^{±1/2}` acting as `𝟙_A ⊗ σ_B^{±1/2}`), and `Tr[Z_AB σ_B] = 2^{H_max(A|B)_{ρ|σ}}`. -/
theorem lemma_B_2 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C]
    (ψ : (A × B) × C → ℂ) (hψ : LeftoverQKD.IsSubnorm (proj ψ))
    (σ : Matrix B B ℂ) (hσ : σ.PosDef) (hσ1 : σ.trace = 1) :
    let ρAB : Matrix (A × B) (A × B) ℂ := QFairEx.ptraceRight (proj ψ)
    let Z : Matrix (A × B) (A × B) ℂ :=
      (((LeftoverQKD.twoPow (((1 / 2 : ℝ) : EReal) * HmaxGiven ρAB σ)).toReal : ℝ) : ℂ) •
        (((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (-1 / 2)) *
          CFC.sqrt (((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (1 / 2)) * ρAB *
            ((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (1 / 2))) *
          ((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (-1 / 2)))
    (Z ⊗ₖ (1 : Matrix C C ℂ) - proj ψ).PosSemidef ∧
      (Z * ((1 : Matrix A A ℂ) ⊗ₖ σ)).trace =
        (((LeftoverQKD.twoPow (HmaxGiven ρAB σ)).toReal : ℝ) : ℂ) := by sorry

end OneShotDecoupling
