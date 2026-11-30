-- Prove2me | Theorems.hex_00.hex_c1.Thm_AvramDividend_BailOut_bailout_verification
-- name    : AvramDividend.BailOut.bailout_verification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:15.908449+00:00
-- url     : https://prove2.me/theorems/00c1ad49-0560-5edd-b3ac-8c7d87bb28a6
-- title:
--   Verification theorem for the bail-out problem ($C^2$ on $(0,\infty)$)
-- statement:
--   Verification theorem for the bail-out dividend problem (a variant of Proposition 4(ii) that only requires $C^2$-smoothness on the open half-line).
--
--   Let $X$ be a spectrally negative Lévy process satisfying the standing assumptions, with generator
--
--   $$
--   \Gamma f(x)=\tfrac{\sigma^2}{2}f''(x)+c f'(x)+\int_{(-\infty,0)}\bigl[f(x+y)-f(x)-f'(x)y\mathbf 1_{\{|y|<1\}}\bigr]\nu(dy),
--   $$
--
--   and let $q>0$, $\varphi>1$. Let $w:\mathbb R\to\mathbb R$ satisfy:
--
--   1. $w$ is continuous on $\mathbb R$, and $w(x)=w(0)+\varphi x$ for $x\le 0$;
--   2. $w$ is $C^2$ on $(0,\infty)$ with $1\le w'(x)\le\varphi$ for $x>0$;
--   3. for every $x>0$ the integrand defining $\Gamma w(x)$ is $\nu$-integrable and $(\Gamma-q)w(x)\le 0$.
--
--   Then for every $x\ge0$ and every admissible bail-out policy $\bar\pi=(L,R)$ (that is, $L,R$ nondecreasing and adapted with $L_0=R_0=0$, $L$ left-continuous, $R$ right-continuous, $V_t=x+X_t-L_t+R_t\ge0$ for $t>0$, and $\int_0^\infty e^{-qt}dR_t<\infty$ a.s.),
--
--   $$
--   \bar v_{\bar\pi}(x)=\mathbb E\Bigl[\int_{[0,\infty)}e^{-qt}dL_t\Bigr]-\varphi\,\mathbb E\Bigl[\int_{[0,\infty)}e^{-qt}dR_t\Bigr]\le w(x).
--   $$
--
--   Consequently the value function satisfies $\bar v_*\le w$ on $[0,\infty)$.
--
--   **Formalization Note** The value is computed in the extended reals from the two expectations in $[0,\infty]$ (with $\infty-\infty=-\infty$). The Stieltjes measure of $L$ includes the initial lump sum $L_{0+}$.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Proposition 4(ii), Section 5

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem bailout_verification {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x →
      Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (π : Policy Ω) (hπ : IsAdmissible Lv q x π) :
    policyValue P q φ π ≤ ((w x : ℝ) : EReal) := by sorry

end AvramDividend.BailOut
