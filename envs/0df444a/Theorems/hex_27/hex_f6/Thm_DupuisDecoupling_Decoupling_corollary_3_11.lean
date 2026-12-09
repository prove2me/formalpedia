-- Prove2me | Theorems.hex_27.hex_f6.Thm_DupuisDecoupling_Decoupling_corollary_3_11
-- name    : DupuisDecoupling.Decoupling.corollary_3_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:15.571517+00:00
-- url     : https://prove2.me/theorems/27f63038-2704-5083-8355-a3d7e08b7310
-- title:
--   Corollary 3.11 — state-merging bound
-- statement:
--   Let $\rho^{AR}$ be a mixed state and $\{M_i^{A\to E}\}_{i=1}^n$ measurement operators ($\sum_iM_i^\dagger M_i=\mathbb I^A$) such that each $M_i$ is a rank-$|E|$ partial isometry. Then
--   $$\int\sum_i\Big\|M_iU\cdot\rho^{AR}-\frac{\pi^E}{n}\otimes\rho^R\Big\|_1\,dU\le\sqrt{|E|\,2^{-H_2(A|R)_\rho}},$$
--   integrating over $\mathbb U(A)$. (The hypotheses force $n|E|=|A|$; no divisibility hypothesis is added.)
--
--   Differences from the source:
--   - encoding: i ∈ {1, …, n} → i : Fin n; reason: Lean convention; same instances
--   - encoding: √(c · 2^{−H₂(A|R)_ρ}) → (c · 2^{−H₂(A|R)_ρ})^{1/2} in [0, ∞]; reason: H₂(A|R)_ρ is finite for a density operator; same value
--   - encoding: ∫_{U(A)} · dU over the Haar measure → Bochner integral against the published normalized Haar probability measure on Matrix.unitaryGroup A ℂ; reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Corollary 3.11, p. 46

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Corollary 3.11** (State merging), p. 46. Let `ρ^{AR}` be a mixed state and
`{M_i^{A→E}}_{i=1}^n` measurement operators (`Σ_i M_i†M_i = I^A`), each a rank-`|E|` partial
isometry. Then `∫ Σ_i ‖M_iU · ρ^{AR} − (π^E/n) ⊗ ρ^R‖₁ dU ⩽ √(|E| 2^{−H₂(A|R)_ρ})` (3.51),
integrating over the unitary group of `A`. -/
theorem corollary_3_11 {A E R : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R]
    (ρ : Matrix (A × R) (A × R) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (n : ℕ) (M : Fin n → Matrix E A ℂ) (hsum : ∑ i, (M i)ᴴ * M i = 1)
    (hM : ∀ i, IsPartialIsometry (M i) ∧ (M i).rank = Fintype.card E) :
    ENNReal.ofReal (∫ U, ∑ i, WildeQIT.traceNorm (conjFirst (M i * (U : Matrix A A ℂ)) ρ -
        (((n : ℂ))⁻¹ • maxMixed E) ⊗ₖ QFairEx.ptraceLeft ρ)
        ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ ((Fintype.card E : ℝ≥0∞) * LeftoverQKD.twoPow (-H2 ρ)) ^ (1 / 2 : ℝ) := by sorry

end DupuisDecoupling.Decoupling
