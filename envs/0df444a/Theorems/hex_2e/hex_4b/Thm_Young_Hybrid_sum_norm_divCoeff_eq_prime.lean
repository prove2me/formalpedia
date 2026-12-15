-- Prove2me | Theorems.hex_2e.hex_4b.Thm_Young_Hybrid_sum_norm_divCoeff_eq_prime
-- name    : Young.Hybrid.sum_norm_divCoeff_eq_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:58.377011+00:00
-- url     : https://prove2.me/theorems/2e4bcf75-8857-51fb-ab45-205b56bb536e
-- title:
--   Summing divisor-restricted coefficients gives tau(ab)
-- statement:
--   $\sum _{e \le  B} \sum  |\gamma  e-part|^2 = \sum  \tau (ab)|\gamma |^2$ for any $B \ge  \lfloor M\rfloor $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Lemma54Two`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54Two.lean#L125-L144

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_d9.hex_01.Def_Young_Hybrid_Lemma54Two
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.sum_norm_divCoeff_eq_prime {M : ℝ} {B : ℕ} (hB : ⌊M⌋₊ ≤ B) (γ : ℕ × ℕ → ℂ) :
    ∑ e ∈ range (B + 1), ∑ x ∈ pairs M, ‖divCoeff e γ x‖ ^ 2 =
      ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * ‖γ x‖ ^ 2 := by sorry
