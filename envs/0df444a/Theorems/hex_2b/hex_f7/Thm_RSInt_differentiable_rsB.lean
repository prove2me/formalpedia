-- Prove2me | Theorems.hex_2b.hex_f7.Thm_RSInt_differentiable_rsB
-- name    : RSInt.differentiable_rsB
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T06:00:57.239164+00:00
-- url     : https://prove2.me/theorems/2bf72c6f-dfaf-44da-9f54-62c39bdf989c
-- title:
--   Analytic dependence of the lower Riemann contour integral
-- statement:
--   Let $c>0$ be real and not an integer. Define
--   $D(z)=e^{\pi iz}-e^{-\pi iz}$ and $H(z)=e^{-\pi iz^2}/D(z)$.
--   Using principal complex powers, the function
--
--   $$s\longmapsto\int_{\mathbb R}H(c+v(1-i))(c+v(1-i))^{s-1}(1-i)\,dv$$
--
--   is complex differentiable on $\mathbb C$.
--
--   This analyticity supports extension of the contour identity.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_reflection/lean/RS_Entire.lean#L251-L273

import Definitions.hex_6f.hex_a3.Def_ArdaRH65K_RS_Entire
import Definitions.hex_a3.hex_b6.Def_ArdaRH65K_RS_Fold
import Definitions.hex_ef.hex_bd.Def_ArdaRH65K_RS_Kernel
import Definitions.hex_17.hex_42.Def_ArdaRH65K_RS_Mellin
import Definitions.hex_e7.hex_0f.Def_ArdaRH65K_RS_Strip
import Mathlib
import Theorems.hex_93.hex_bd.Thm_RSInt_differentiable_integral_cpow
import Theorems.hex_61.hex_eb.Thm_RSInt_norm_rsH_le
/-  RS_Entire.lean -- lane RS, ANDURIL brick B2 (the Riemann-Siegel integral), part 5:
    holomorphy in `s` of the two Riemann-Siegel line integrals, and the chi factor.
    Mathlib-only (imports `RS_Fold`).

    ## Contents (no `sorry`, no `native_decide`, no new axioms)

      * `differentiable_integral_cpow` : a generic parametric-holomorphy lemma:
            s |-> int W(v) X(v)^s dv   is entire
        for continuous W with a Gaussian tail and a continuous line X in the slit plane with
        m <= |X v| <= alpha + beta |v|.
      * `differentiable_rsA`, `differentiable_rsB` : s |-> lineUp c (rsG x^(-s)) and
        s |-> lineDn c (rsH x^(s-1)) are entire for every c > 0 that is not an integer.
      * `rsChi s = pi^(s - 1/2) Gamma((1-s)/2) / Gamma(s/2)`, holomorphic off {1, 3, 5, ...}
        (`differentiableAt_rsChi`), with the Gamma-function identity
            rsChi s * Gamma s * (2 cos(pi s / 2)) = (2 pi)^s     (Re s > 0)
        (`rsChi_mul_Gamma_cos`, reflection + duplication).

    conjecture1_proved = False.
-/


open Complex MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

section
namespace RSInt
end RSInt
open RSInt

/-! ## 1. A generic parametric-holomorphy lemma -/







/-! ## 2. The two Riemann-Siegel line integrals are entire in `s` -/

theorem RSInt.differentiable_rsB {c : ℝ} (hc : 0 < c) (hcl : ∀ m : ℤ, (m : ℝ) ≠ c) :
    Differentiable ℂ (fun s : ℂ => lineDn c (fun x => rsH x * x ^ (s - 1))) := by sorry
