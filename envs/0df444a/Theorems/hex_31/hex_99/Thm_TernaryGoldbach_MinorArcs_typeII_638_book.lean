-- Prove2me | Theorems.hex_31.hex_99.Thm_TernaryGoldbach_MinorArcs_typeII_638_book
-- name    : TernaryGoldbach.MinorArcs.typeII_638_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T19:57:45.231184+00:00
-- url     : https://prove2.me/theorems/319983c9-ba3b-5f4a-8447-2f201f1d34ec
-- title:
--   Type II analytic core (Helfgott 6.38), general parameters
-- statement:
--   ## Analytic core of the a1 case: Helfgott's estimate (6.38)
--
--   For a rational approximation $2\alpha=a/q+k+\beta$ with $|\beta|\le 1/(qQ)$, $1\le q$, $x>0$, $1\le U$, $2\cdot10^6\le V$, $3.5(x/U)\le Q$, $e\le\theta$ and $V\le2\theta q\le x/U$, the Type II sum satisfies the explicit split large-sieve bound (6.38): a totient term on $[V,2\theta q]$, a $\kappa_1$-weighted term, and the $\sqrt{x^2/(16q)+qx}$ main term with logarithmic factors, plus the non-prime contribution.
--
--   The a1 book node specialises $x=T^3$, $Q=Q_2(T)$, $\theta=8$, $U=U_2(T)$, $V=V_2(T)$ and proves the resulting numerical inequality; that reduction lives in the parent. This node isolates the analytic large-sieve input. It assumes the Platt verification and the Ramaré–Möbius bound through `Fact` instances.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/TypeIITotalGen.lean`, theorem `typeII_638` (Helfgott (6.38)).
-- source:
--   calr3/ternary-goldbach, TypeIITotalGen.lean, typeII_638 (Helfgott 6.38)

import Mathlib
import Definitions.hex_1c.hex_ea.Def_TG29c1
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem typeII_638_book {α x Q θ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hθ : rexp 1 ≤ θ)
    (hVA : (V : ℝ) ≤ 2 * θ * q) (hAU : 2 * θ * q ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * x * √(1 / 4 / (2 * Nat.totient q)) * √((Real.log (x / (U * (2 * θ * q))) +
        Real.log (2 * q) * (Real.log (Real.log (x / U / (2 * q))) -
          Real.log (Real.log (2 * θ * q / (2 * q))))) *
        (0.15107 * Real.log (x / (U * (2 * θ * q))) + 0.0231 + 2 * zeta3 * √(x / (2 * θ * q)) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      4 * (√(kap1 x U V) * (√(x ^ 2 / (16 * q) + q * x) * (2 / 3 *
        (Real.log (2 * θ * q) * √(Real.log (2 * θ * q)) - Real.log V * √(Real.log V))) +
        x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (2 * θ * q)) * √(2 * θ * q))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end TernaryGoldbach.MinorArcs
