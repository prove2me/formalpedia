-- Prove2me | Theorems.hex_33.hex_ed.Thm_DupuisDecoupling_Decoupling_theorem_3_7
-- name    : DupuisDecoupling.Decoupling.theorem_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:15.620118+00:00
-- url     : https://prove2.me/theorems/33ed0473-d2a3-5ac9-a232-00664ef0db86
-- title:
--   Theorem 3.7 — the decoupling theorem for a Haar-random unitary followed by a completely positive map
-- statement:
--   Let $\rho^{AR}$ be a density operator, $\mathcal T^{A\to E}$ any completely positive superoperator (not necessarily trace preserving), and $\omega^{A'E}=(\mathcal T\otimes\mathcal I^{A'})(\Phi^{AA'})$. Then
--   $$\int_{\mathbb U(A)}\big\|\mathcal T(U\cdot\rho^{AR})-\omega^E\otimes\rho^R\big\|_1\,dU\le2^{-\frac12H_2(A'|E)_\omega-\frac12H_2(A|R)_\rho},$$
--   where $\int\cdot\,dU$ is the integral over the normalized Haar measure on the unitaries $U^A$ acting on $A$, $\omega^E=\mathrm{Tr}_{A'}\omega^{A'E}$ and $\rho^R=\mathrm{Tr}_A\rho^{AR}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, R, E and operators on A ⊗ R → ℂ^A for finite types, matrices indexed by A × R; reason: Lean convention; same instances
--   - encoding: ω^{A′E} = (T ⊗ I^{A′})(Φ^{AA′}) → (I^{A′} ⊗ T)(Φ^{A′A}) on A′ × E; reason: Φ is symmetric under exchanging its two factors; same operator with the conditioning system second
--   - encoding: real bound 2^{−½H₂(A′|E)_ω − ½H₂(A|R)_ρ} → both sides in [0, ∞] with EReal entropies and 2^{−∞} = 0; reason: H₂(A′|E)_ω = +∞ when ω = 0 (T = 0); otherwise the same real value
--   - encoding: ∫_{U(A)} · dU over the Haar measure → Bochner integral against the published normalized Haar probability measure on Matrix.unitaryGroup A ℂ; reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.7, p. 38

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Theorem 3.7** (p. 38). Let `ρ^{AR}` be a density operator, `T^{A→E}` any completely positive
superoperator and `ω^{A′E} = (T ⊗ I^{A′})(Φ^{AA′})`. Then
`∫_{U(A)} ‖T(U · ρ^{AR}) − ω^E ⊗ ρ^R‖₁ dU ⩽ 2^{−½H₂(A′|E)_ω − ½H₂(A|R)_ρ}` (3.27), the integral
against the normalized Haar measure on the unitary group of `A`; compared in `[0, ∞]`
(`2^{−∞} = 0`). -/
theorem theorem_3_7 {A E R : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R]
    (ρ : Matrix (A × R) (A × R) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) (hT : IsCP T) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
        QFairEx.ptraceLeft (choiOmega T) ⊗ₖ QFairEx.ptraceLeft ρ)
        ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * H2 (choiOmega T)) -
          ((1 / 2 : ℝ) : EReal) * H2 ρ) := by sorry

end DupuisDecoupling.Decoupling
