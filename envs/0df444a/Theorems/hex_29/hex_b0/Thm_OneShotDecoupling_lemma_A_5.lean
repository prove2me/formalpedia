-- Prove2me | Theorems.hex_29.hex_b0.Thm_OneShotDecoupling_lemma_A_5
-- name    : OneShotDecoupling.lemma_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:18.958594+00:00
-- url     : https://prove2.me/theorems/29b04897-62cc-5d66-b0ea-b8833b4de578
-- title:
--   Lemma A.5 — $H_{\min}(A|BX)_\rho=-\log\sum_xp_x2^{-H_{\min}(A|B)_{\rho^x}}$
-- statement:
--   Let $\rho_{ABX}=\sum_xp_x\rho^x_{AB}\otimes|x\rangle\langle x|_X\in\mathcal S_=(\mathcal H_{ABX})$ with $\rho^x_{AB}\in\mathcal S_=(\mathcal H_{AB})$ for all $x$. Then $H_{\min}(A|BX)_\rho=-\log\big(\sum_xp_x2^{-H_{\min}(A|B)_{\rho^x}}\big)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: ρ_ABX = Σ_x p_x ρ^x_AB ⊗ |x⟩⟨x|_X ∈ S_=(H_ABX) with ρ^x_AB ∈ S_= → p_x ≥ 0 and Σ_x p_x = 1, ρ^x states, |x⟩ the standard basis of C^X (cqState on A × (B × X)); reason: positivity and unit trace of ρ_ABX with normalized ρ^x are equivalent to p being a probability vector; any orthonormal basis is mapped to the standard one by a unitary on X, which leaves every entropy unchanged
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma A.5, p. 32

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma A.5**, p. 32, (130). Let `ρ_ABX = Σ_x p_x ρ^x_AB ⊗ |x⟩⟨x|_X ∈ S_=(H_ABX)` with
`ρ^x_AB ∈ S_=(H_AB)` (so `p` is a probability vector). Then
`H_min(A|BX)_ρ = −log(Σ_x p_x 2^{−H_min(A|B)_{ρ^x}})`. -/
theorem lemma_A_5 {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    [DecidableEq X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρx : X → Matrix (A × B) (A × B) ℂ) (hρx : ∀ x, LeftoverQKD.IsState (ρx x)) :
    LeftoverQKD.minEntropy (cqState p ρx) =
      -LeftoverQKD.log2E (∑ x, ENNReal.ofReal (p x) *
        LeftoverQKD.twoPow (-LeftoverQKD.minEntropy (ρx x))) := by sorry

end OneShotDecoupling
