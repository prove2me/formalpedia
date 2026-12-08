-- Prove2me | Theorems.hex_15.hex_1b.Thm_PlanckThermal_eq_G8
-- name    : PlanckThermal.eq_G8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:52.942323+00:00
-- url     : https://prove2.me/theorems/151b4b84-972a-58d9-899a-d2b107771d7e
-- title:
--   Eq. (G.8) — decaying coupling $g(t)=\sqrt{a/(t+b)}$: closed double-integral form of $p(t)$
-- statement:
--   In units $\hbar=1$, let $a,b,\beta>0$, $E\in\mathbb R$, $p(0)\in[0,1]$, $t\ge0$, and $p(t)$ the expression (G.4) with $g(s)=\sqrt{a/(s+b)}$. Then
--
--   $$
--   p(t)=\frac12+\Big(p(0)-\frac12\Big)\Big(\frac b{t+b}\Big)^a-\frac1{2\beta}\,\frac a{(t+b)^a}\int_0^t\!\!\int_0^tds\,ds'\,(s+b)^{\frac{a-1}2}(s'+b)^{\frac{a-1}2}\,\frac{\sin(E(s-s'))}{\sinh(\pi(s-s')/\beta)},
--   $$
--
--   the integrand at $s=s'$ being its limit $(s+b)^{a-1}E\beta/\pi$.
--
--   Couplings decaying like $t^{-1/2}$ are the fastest decay compatible with exact thermalization at $t=\infty$; this closed form is used for Fig. S6.
--
--   Differences from the source:
--   - reading: $p(t)$, the occupation of the dot in the resonant-level model → the expression (G.4) for $p(t)$, taken as a definition; reason: the paper derives (G.4) "following Ref. [33]" in a wide-band thermodynamic limit it does not spell out
--   - encoding: $\sin(E(s-s'))/\sinh(\pi(s-s')/\beta)$ at $s=s'$ ($0/0$) → its limit $E\beta/\pi$; reason: continuous extension; a null set in any case
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (G.8), p. SM 14 (PDF p. 21)

import Mathlib
import Definitions.hex_ca.hex_8a.Def_PlanckThermal_ResonantLevel

open MeasureTheory

namespace PlanckThermal

/-- **Eq. (G.8)** (resonant level with decaying coupling, p. SM 14; units `ℏ = 1`). For
`g(t) = √(a/(t + b))` with `a, b > 0`, `β > 0`, `E ∈ ℝ`, `p(0) ∈ [0, 1]` and `t ≥ 0`, the expression
(G.4) equals
`p(t) = 1/2 + (p(0) − 1/2)(b/(t + b))^a − (1/(2β)) (a/(t + b)^a)
   ∫₀ᵗ∫₀ᵗ ds ds' (s + b)^{(a−1)/2} (s' + b)^{(a−1)/2} sin(E(s − s'))/sinh(π(s − s')/β)`,
the integrand at `s = s'` being its limit `(s + b)^{a−1} Eβ/π`. -/
theorem eq_G8 (a b β E p0 t : ℝ) (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hp0 : 0 ≤ p0)
    (hp1 : p0 ≤ 1) (ht : 0 ≤ t) :
    let kern : ℝ → ℝ := fun u =>
      if u = 0 then E * β / Real.pi else Real.sin (E * u) / Real.sinh (Real.pi * u / β)
    occupation (fun s => Real.sqrt (a / (s + b))) β E p0 t =
      1 / 2 + (p0 - 1 / 2) * (b / (t + b)) ^ a -
        1 / (2 * β) * (a / (t + b) ^ a) *
          ∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t,
            (s + b) ^ ((a - 1) / 2) * (s' + b) ^ ((a - 1) / 2) * kern (s - s') := by sorry

end PlanckThermal
