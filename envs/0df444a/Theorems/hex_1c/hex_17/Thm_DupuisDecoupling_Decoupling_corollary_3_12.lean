-- Prove2me | Theorems.hex_1c.hex_17.Thm_DupuisDecoupling_Decoupling_corollary_3_12
-- name    : DupuisDecoupling.Decoupling.corollary_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:10.12543+00:00
-- url     : https://prove2.me/theorems/1c17a3f5-2516-57c5-a651-29811df22736
-- title:
--   Corollary 3.12 — random-subspace bound
-- statement:
--   Let $\rho^{AR}$ be a mixed state and $V^{A\to E}$ a fixed rank-$|E|$ partial isometry. Then
--   $$\int\Big\|\frac{|A|}{|E|}VU\cdot\rho^{AR}-\pi^E\otimes\rho^R\Big\|_1\,dU\le\sqrt{|E|\,2^{-H_2(A|R)_\rho}}.$$
--
--   Differences from the source:
--   - encoding: √(c · 2^{−H₂(A|R)_ρ}) → (c · 2^{−H₂(A|R)_ρ})^{1/2} in [0, ∞]; reason: H₂(A|R)_ρ is finite for a density operator; same value
--   - encoding: ∫_{U(A)} · dU over the Haar measure → Bochner integral against the published normalized Haar probability measure on Matrix.unitaryGroup A ℂ; reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Corollary 3.12, p. 46

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Corollary 3.12** (Random subspaces), p. 46. Let `ρ^{AR}` be a mixed state and `V^{A→E}` a fixed
rank-`|E|` partial isometry. Then
`∫ ‖(|A|/|E|) VU · ρ^{AR} − π^E ⊗ ρ^R‖₁ dU ⩽ √(|E| 2^{−H₂(A|R)_ρ})` (3.54). -/
theorem corollary_3_12 {A E R : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R]
    (ρ : Matrix (A × R) (A × R) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (V : Matrix E A ℂ) (hV : IsPartialIsometry V) (hrank : V.rank = Fintype.card E) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm
        (((Fintype.card A : ℂ) / (Fintype.card E : ℂ)) • conjFirst (V * (U : Matrix A A ℂ)) ρ -
          maxMixed E ⊗ₖ QFairEx.ptraceLeft ρ)
        ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ ((Fintype.card E : ℝ≥0∞) * LeftoverQKD.twoPow (-H2 ρ)) ^ (1 / 2 : ℝ) := by sorry

end DupuisDecoupling.Decoupling
