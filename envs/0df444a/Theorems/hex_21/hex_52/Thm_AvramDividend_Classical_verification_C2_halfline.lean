-- Prove2me | Theorems.hex_21.hex_52.Thm_AvramDividend_Classical_verification_C2_halfline
-- name    : AvramDividend.Classical.verification_C2_halfline
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:21:44.476744+00:00
-- url     : https://prove2.me/theorems/2152b332-9e26-5b95-9caf-ea8020a12fb1
-- title:
--   Verification theorem for a $C^2(0,\infty)$ solution of the dividend HJB inequality
-- statement:
--   Let $X$ be a spectrally negative Lévy process with Lévy triplet $(c,\sigma,\nu)$ and generator
--   $$\Gamma f(y)=\tfrac{\sigma^2}{2}f''(y)+cf'(y)+\int_{(-\infty,0)}\bigl[f(y+z)-f(y)-f'(y)z\mathbf 1_{\{|z|<1\}}\bigr]\nu(dz),$$
--   let $q>0$ be the discount rate and let $C\in(0,\infty]$ be a cap.
--
--   Let $w:\mathbb R\to\mathbb R$ satisfy:
--   1. $w=0$ on $(-\infty,0)$, $w(0)=0$ and $w$ is continuous on $[0,\infty)$;
--   2. $w$ is $C^2$ on the whole half-line $(0,\infty)$ and $w'(y)\ge 1$ for every $y>0$;
--   3. $\Gamma w(y)-qw(y)\le 0$ for every $y\in(0,C)$.
--
--   Then for every initial capital $x\in[0,C]$ and every admissible dividend strategy $\pi\in\Pi_{\le C}$ (admissible strategies keeping the risk process $U_t=x+X_t-L^\pi_t$ below $C$ for $t>0$),
--   $$v_\pi(x)=\mathbf E\Bigl[\int_{[0,\sigma^\pi)\cup\{0\}}e^{-qt}\,dL^\pi_t\Bigr]\le w(x).$$
--
--   This is the verification part of Proposition 4(i) of Avram–Palmowski–Pistorius for a candidate value function that is $C^2$ on all of $(0,\infty)$ and vanishes continuously at $0$ — the situation of $v_{c^*}$ when $X$ has unbounded variation (where $W^{(q)}(0)=0$ and, under the smoothness proviso of Theorem 2, $v_{c^*}\in C^2(0,\infty)$). Together with the bounded-variation verification theorem it closes the upper-bound half of Theorem 2.
--
--   **Formalization Note** No bounded-variation or standing assumption is needed; the cap $C$ is an extended nonnegative real, with $C=\infty$ meaning no cap. Generator integrability is not assumed: it follows from the $C^2$ regularity on $(0,\infty)$ and continuity of $w$.
-- source:
--   Avram, Palmowski, Pistorius, On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17 (2007), arXiv:math/0702893v1, p. 18 Proposition 4(i) and its proof p. 19 (verification inequality w ≥ sup_{Π≤C} v_π)

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem AvramDividend.Classical.verification_C2_halfline
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw00 : w 0 = 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w (Ioi 0))
    (hw_grad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.generator w y - q * w y ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by sorry
