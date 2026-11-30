-- Prove2me | Theorems.hex_2f.hex_7d.Thm_OnlineSteinitz_Reduction_local_mgf_bounds
-- name    : OnlineSteinitz.Reduction.local_mgf_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:40.118299+00:00
-- url     : https://prove2.me/theorems/2f7d40aa-d3a2-42aa-a158-820320d4d3a7
-- title:
--   Fixed-stream local exponential moments of an augmented subgaussian signer
-- statement:
--   Let a randomized signer in dimension $D=d+1$ have terminal subgaussian scale $\Sigma$ at capacity $m$: for every fixed stream $z_1,\dots,z_m$ in the Euclidean unit ball and every $\theta\in\mathbb R^{D}$, $\mathbb E\exp\langle\theta,\sum_i\varepsilon_iz_i\rangle\le\exp(\Sigma^2\|\theta\|^2/2)$. Feed it the augmented vectors $(x_i,1)/\sqrt2$ of a fixed stream $x_1,\dots,x_m$ in the unit ball of $\mathbb R^d$, let $\varepsilon_i$ be its proposed signs, $q=\sum_i\varepsilon_i$, $\mu=\frac1m\sum_ix_i$ and $Y=\sum_i\varepsilon_i(x_i-\mu)$. Then for every $\theta\in\mathbb R^d$ and $\lambda\in\mathbb R$ the variables below are integrable and
--   $$\mathbb E\,e^{\langle\theta,Y\rangle/2}\le e^{\Sigma^2\|\theta\|^2/2},\qquad \mathbb E\,e^{\lambda q}\le e^{\Sigma^2\lambda^2}.$$
--
--   These are the fixed-stream forms of (2.7) and (2.8) in Lemma 2.3; conditioning on the strict-ancestor tapes reduces the conditional statements to them.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Lemma 2.3, equations (2.7)–(2.8) and their proof (pp.8–9)

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem local_mgf_bounds {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Signer (Vec (d + 1)) Ω) (hr : MeasurableSigner r)
    (sigma : ℝ) (hs : HasScale μ m r sigma) (x : Fin m → Vec d) (hx : ∀ i, ‖x i‖ ≤ 1)
    (θ : Vec d) (lam : ℝ) :
    Integrable (fun t => Real.exp (inner ℝ θ
        (centeredSum (repair m (signHistory (augmentedRule r) t (List.ofFn x)))) / 2)) μ ∧
      ∫ t, Real.exp (inner ℝ θ
          (centeredSum (repair m (signHistory (augmentedRule r) t (List.ofFn x)))) / 2) ∂μ ≤
        Real.exp (sigma ^ 2 * ‖θ‖ ^ 2 / 2) ∧
      Integrable (fun t => Real.exp
        (lam * signedCount (signHistory (augmentedRule r) t (List.ofFn x)))) μ ∧
      ∫ t, Real.exp (lam * signedCount (signHistory (augmentedRule r) t (List.ofFn x))) ∂μ ≤
        Real.exp (sigma ^ 2 * lam ^ 2) := by sorry

end OnlineSteinitz.Reduction
