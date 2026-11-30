-- Prove2me | Theorems.hex_18.hex_71.Thm_BrickworkPorterThomas_Convergence_beta_shift
-- name    : BrickworkPorterThomas.Convergence.beta_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:39.453437+00:00
-- url     : https://prove2.me/theorems/187155ae-f0fe-50da-ad02-6e9d8f934446
-- title:
--   Translation regularity of scaled Beta(1, D-1) laws
-- statement:
--   Let $D\ge 2$ be an integer, $r>0$ and $s\in\mathbb R$. If $B\sim\mathrm{Beta}(1,D-1)$, the law of $rB$ has the decreasing density $\frac{D-1}{r}(1-x/r)^{D-2}$ on $[0,r]$, and therefore
--
--   $$
--   d_{TV}\big(\mathcal L(rB),\mathcal L(rB+s)\big)\le\frac{(D-1)|s|}{r}.
--   $$
--
--   With $D=2^n$ and $r=1$ this is the translation regularity of the exact Haar output law (Definition 2.2 of the source); with $D=4$ it controls the output of the final Haar gate, whose output probability is $R\cdot B$ with $B\sim\mathrm{Beta}(1,3)$ (Lemma 5.2).
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Definition 2.2 (p. 5) and Lemma 5.2, Eqs. (104)–(106), pp. 15–16

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem beta_shift (D : ℕ) (hD : 2 ≤ D) (r : ℝ) (hr : 0 < r) (s : ℝ) :
    FoundationsRL.DECLower.tvDist
        ((ProbabilityTheory.betaMeasure 1 ((D - 1 : ℕ) : ℝ)).map (r * ·))
        (((ProbabilityTheory.betaMeasure 1 ((D - 1 : ℕ) : ℝ)).map (r * ·)).map (· + s)) ≤
      ((D - 1 : ℕ) : ℝ) * |s| / r := by sorry

end BrickworkPorterThomas.Convergence
