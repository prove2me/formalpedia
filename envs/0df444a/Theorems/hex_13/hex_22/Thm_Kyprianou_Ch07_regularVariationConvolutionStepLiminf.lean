-- Prove2me | Theorems.hex_13.hex_22.Thm_Kyprianou_Ch07_regularVariationConvolutionStepLiminf
-- name    : Kyprianou.Ch07.regularVariationConvolutionStepLiminf
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T11:12:14.189641+00:00
-- url     : https://prove2.me/theorems/13224fef-0cb2-5e63-b2d5-6bba0f1ebdff
-- title:
--   Convolution step, lower bound: liminf of the (n+1)-fold tail ratio
-- statement:
--   Let $\Pi_H$ be a measure on $\mathbb{R}$ vanishing on $(-\infty,0]$ with $0 < \Pi_H(1,\infty) < \infty$ whose tail $\bar\Pi_H(x) = \Pi_H(x,\infty)$ is regularly varying at infinity with index $-\alpha$, $\alpha > 0$. Let $\nu$ be the normalised large-jump law, namely $\Pi_H$ restricted to $(1,\infty)$ and divided by $\Pi_H(1,\infty)$, and write $\nu^{*k}$ for its $k$-fold convolution power. Fix $n \geq 2$ and assume the exact $n$-fold asymptotic $\nu^{*n}(x,\infty) / (n\,\bar\nu(x)) \to 1$ as $x \to \infty$. Then the $(n+1)$-fold tail ratio is eventually bounded below by $1 - \varepsilon$ for every $\varepsilon > 0$: eventually in $x$, $1 - \varepsilon \leq \nu^{*(n+1)}(x,\infty) / ((n+1)\,\bar\nu(x))$. This is the lower (liminf) half of the induction step of the one-big-jump principle for regularly varying tails.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Levy Processes, Springer, Ch. 7, Section 7.4; lower half of the induction step behind Lemma 7.15 (decomposition of Kyprianou.Ch07.regularVariationConvolutionStep_v2).

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.regularVariationConvolutionStepLiminf
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha))
    (n : Nat) (hn : 2 ≤ n)
    (hConv : Tendsto (fun x : Real =>
        ((convolutionPower (largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal /
          (((n : Nat) : Real) * ((largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)))
    (ε : Real) (hε : 0 < ε) :
    ∀ᶠ x : Real in atTop,
      1 - ε ≤ ((convolutionPower (largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal /
        (((n + 1 : Nat) : Real) * ((largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) := by
  sorry
