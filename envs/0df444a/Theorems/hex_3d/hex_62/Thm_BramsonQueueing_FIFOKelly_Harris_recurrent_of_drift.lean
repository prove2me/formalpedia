-- Prove2me | Theorems.hex_3d.hex_62.Thm_BramsonQueueing_FIFOKelly_Harris_recurrent_of_drift
-- name    : BramsonQueueing.FIFOKelly.Harris.recurrent_of_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:39:36.424684+00:00
-- url     : https://prove2.me/theorems/3d621f6a-fb49-40d0-9af6-679c98eee387
-- title:
--   Multiplicative Foster drift with petite sublevel sets gives Harris recurrence
-- statement:
--   Let $(X(t))_{t\ge0}$ be a continuous-time strong Markov family on a Borel metric space $S$ with transition kernels $P^t(x,\cdot)$, and let $V:S\to[0,\infty)$. Assume every sublevel set $\{V\le\kappa\}$, $\kappa>0$, is petite (for some probability measure $a$ on $[0,\infty)$ with $a(\{0\})=0$ and nonzero $\nu$, $\nu(B)\le\int P^t(x,B)\,a(dt)$ on the set), and the multiplicative Foster drift holds: for some $c>0$, $\varepsilon\in(0,1)$, $\kappa_0>0$, with $m(x)=\max(V(x),\kappa_0)$,
--   $$\mathbb E_x V(X(t))\le(1-\varepsilon)\,m(x)\qquad\text{whenever } c\,m(x)\le t\le 2c\,m(x).$$
--
--   Then $X$ is **Harris recurrent**: there is a nonzero $\sigma$-finite measure $\varphi$ such that for every measurable $B$ with $\varphi(B)>0$ and every initial state $x$,
--   $$\int_0^\infty \mathbf 1_B(X(t))\,dt=\infty\qquad\text{almost surely.}$$
--
--   This is the recurrence half of the Multiplicative Foster Criterion (Proposition 4.6 with Theorem 4.1(a)) used in Theorem 4.16.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.1-4.2: Theorem 4.1(a), definition (4.9)-(4.10) and Proposition 4.6, printed pp. 87-94 (PDF 95-102)

import Definitions.hex_96.hex_e7.Def_BramsonQueueing_FIFOKelly_Markov

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set
open scoped ENNReal NNReal

theorem Harris.recurrent_of_drift {S Ω : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace Ω] (F : MarkovFamily S Ω) (V : S → ℝ)
    (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite F {x | V x ≤ κ})
    (hdrift : ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀)) :
    ∃ φ : Measure S, φ ≠ 0 ∧ SigmaFinite φ ∧
      ∀ B, MeasurableSet B → 0 < φ B → ∀ x,
        ∀ᵐ ω ∂F.probability,
          (∫⁻ t : ℝ in Ici 0, B.indicator (fun _ => (1 : ℝ≥0∞))
            (F.path x (Real.toNNReal t) ω)) = ⊤ := by sorry

end BramsonQueueing.FIFOKelly
