-- Prove2me | Theorems.hex_16.hex_b8.Thm_OneShotDecoupling_theorem_3_3
-- name    : OneShotDecoupling.theorem_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:54.680633+00:00
-- url     : https://prove2.me/theorems/16b8438a-b9fc-5f1f-b282-f2b812a68a58
-- title:
--   Theorem 3.3 (Non-Smooth Decoupling Theorem) — Haar-averaged decoupling error $\le2^{-\frac12H_2(A|E)_\rho-\frac12H_2(A|B)_\tau}$
-- statement:
--   Let $\rho_{AE}\in\mathcal S_\le(\mathcal H_{AE})$ and let $\mathcal T_{A\to B}$ be a CPM (no trace condition) with Choi–Jamiołkowski representation $\tau_{AB}=J(\mathcal T)$. Then
--   $$\int_{\mathbb U(A)}\big\|\mathcal T_{A\to B}(U_A\rho_{AE}U_A^\dagger)-\tau_B\otimes\rho_E\big\|_1\,dU\le2^{-\frac12H_2(A|E)_\rho-\frac12H_2(A|B)_\tau},\qquad(30)$$
--   the integral being over the normalized Haar measure on the full unitary group of $\mathcal H_A$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: real inequality with right side 2^{x} (x possibly −∞) → both sides in [0, ∞]: ENNReal.ofReal of the left side, LeftoverQKD.twoPow (2^{−∞} = 0) on the right; reason: the left side is a finite nonnegative real and the exponent is never +∞ on a normalized ρ, so the comparison is the printed one
--   - encoding: ∫ dU over the normalized Haar measure on the full unitary group of H_A → Bochner integral against the published haarU A (Mathlib Haar measure on Matrix.unitaryGroup A C normalized to total mass 1); reason: the integrand is continuous on a compact group, hence integrable; same value
--   - reading: H_2 (Definition 2.9) uses σ_B^{−1/4} for σ_B ∈ S_=(H_B) and is defined for ρ ∈ S_≤ → supremum over normalized σ_B with supp ρ_B ⊆ supp σ_B, σ_B^{−1/4} the inverse power on the support; the formula is applied to every PSD operator (τ = J(T) of an arbitrary CPM may have trace > 1); reason: σ_B^{−1/4} is undefined off the support; with a generalized inverse and σ_B ⊥ ρ_B the trace would be 0 and H_2 = +∞, which would make (30) claim 0 ≥ a positive average; Theorem 3.3 itself applies H_2 to τ of any CPM
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Theorem 3.3, p. 10

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Theorem 3.3** (Non-Smooth Decoupling Theorem), p. 10, (30). Let `ρ_AE ∈ S_≤(H_AE)` and let
`T_{A→B}` be a CPM (no trace condition) with `τ_AB = J(T)`. Then
`∫_{𝕌(A)} ‖T_{A→B}(U_A ρ_AE U_A†) − τ_B ⊗ ρ_E‖₁ dU ≤ 2^{−½H_2(A|E)_ρ − ½H_2(A|B)_τ}`
(normalized Haar measure; compared in `[0, ∞]`, `2^{−∞} = 0`). -/
theorem theorem_3_3 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ρ : Matrix (A × E) (A × E) ℂ) (hρ : LeftoverQKD.IsSubnorm ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : IsCPM T) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
        QFairEx.ptraceLeft (choi T) ⊗ₖ QFairEx.ptraceLeft ρ) ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * H2 ρ) -
          ((1 / 2 : ℝ) : EReal) * H2 (choi T)) := by sorry

end OneShotDecoupling
