-- Prove2me | Theorems.hex_27.hex_68.Thm_DupuisDecoupling_Decoupling_theorem_3_9
-- name    : DupuisDecoupling.Decoupling.theorem_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:15.669111+00:00
-- url     : https://prove2.me/theorems/2768857f-7464-5ec0-ba72-b88b7a4a207e
-- title:
--   Theorem 3.9 — concentration of the decoupling error over $U$ (for every $r\ge0$)
-- statement:
--   In the scenario of Theorem 3.7 ($\rho^{AR}$ a density operator, $\mathcal T^{A\to E}$ completely positive, $\omega^{A'E}=(\mathcal T\otimes\mathcal I^{A'})(\Phi^{AA'})$), for every $r\ge0$,
--   $$\Pr_U\Big\{\big\|\mathcal T(U\cdot\rho^{AR})-\omega^E\otimes\rho^R\big\|_1\ge2^{-\frac12H_2(A'|E)_\omega-\frac12H_2(A|R)_\rho}+r\Big\}\le2e^{-\frac{|A|r^2}{16K^2\|\rho^A\|_\infty}},$$
--   where $K=\max\{\|\mathcal T(X)\|_1:X\in\mathrm{Herm}(A),\|X\|_1\le1\}$, $\|\cdot\|_\infty$ is the largest singular value, and $U$ is Haar distributed on $\mathbb U(A)$.
--
--   Differences from the source:
--   - reading: r unquantified → r ≥ 0; reason: r is a deviation parameter of a tail bound, left unquantified on pp. 43-44; the proof applies the concentration bound (3.49) with deviation δ = r, which is a statement about δ ≥ 0, so the intended range is r ≥ 0 (r = 0 included, where the bound 2 is trivial); read literally for every real r the claim fails at very negative r (T = id on a qubit, R trivial, ρ = |0⟩⟨0|, r = −(√2 + 10): the event is certain while 2e^{−2r²/16} < 10^{−5}), which is not the intended statement
--   - encoding: at K = 0 (only T = 0) the exponent −|A|r²/(16K²‖ρ^A‖_∞) is undefined → real division by 0 gives exponent 0 and the bound 2; reason: the printed expression has no value there; the event has probability 0 for r > 0
--   - encoding: K = max{…} → real supremum of the same set; reason: the set is nonempty and bounded and the maximum is attained; same value
--   - encoding: finite-dimensional Hilbert spaces A, R, E and operators on A ⊗ R → ℂ^A for finite types, matrices indexed by A × R; reason: Lean convention; same instances
--   - encoding: ω^{A′E} = (T ⊗ I^{A′})(Φ^{AA′}) → (I^{A′} ⊗ T)(Φ^{A′A}) on A′ × E; reason: Φ is symmetric under exchanging its two factors; same operator with the conditioning system second
--   - encoding: event ‖·‖₁ ≥ 2^{−½H₂ − ½H₂} + r → comparison in [0, ∞] with EReal entropies and 2^{−∞} = 0; reason: the threshold is finite or 0; same event
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.9, pp. 43-44

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Theorem 3.9** (p. 43), corrected: `r ⩾ 0`. In the scenario of Theorem 3.7, for every `r ⩾ 0`,
`Pr_U{‖T(U · ρ^{AR}) − ω^E ⊗ ρ^R‖₁ ⩾ 2^{−½H₂(A′|E)_ω − ½H₂(A|R)_ρ} + r}
  ⩽ 2 e^{−|A| r² / (16 K² ‖ρ^A‖_∞)}` (3.48), with
`K = max{‖T(X)‖₁ : X ∈ Herm(A), ‖X‖₁ ⩽ 1}`, `‖·‖_∞` the largest singular value and `U` Haar
distributed on the unitary group of `A`. -/
theorem theorem_3_9 {A E R : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R]
    (ρ : Matrix (A × R) (A × R) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) (hT : IsCP T) (r : ℝ) (hr : 0 ≤ r) :
    QAdvFew.PoQOracle.Supplement.haarU A
        {U | LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * H2 (choiOmega T)) -
              ((1 / 2 : ℝ) : EReal) * H2 ρ) + ENNReal.ofReal r ≤
            ENNReal.ofReal (WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
              QFairEx.ptraceLeft (choiOmega T) ⊗ₖ QFairEx.ptraceLeft ρ))}
      ≤ ENNReal.ofReal (2 * Real.exp (-((Fintype.card A : ℝ) * r ^ 2) /
          (16 * herm11Norm T ^ 2 * opNorm (QFairEx.ptraceRight ρ)))) := by sorry

end DupuisDecoupling.Decoupling
