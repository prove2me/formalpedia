-- Prove2me | Theorems.hex_33.hex_68.Thm_DetPermanentApprox_Alg_optimize_correct
-- name    : DetPermanentApprox.Alg.optimize_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:35:12.586004+00:00
-- url     : https://prove2.me/theorems/3368328b-227b-4159-860f-7cac04537f1b
-- title:
--   Correctness of the surrogate minimization phase
-- statement:
--   Let $n\ge2$, $s\ge2$, and let $C$ be an $n\times n$ rational matrix forming admissible rounded data with precision $p$: entries in $[0,1]$ of the form $k/2^p$, $\operatorname{per}C\ge1$, and total support. Let $Q$ be the output `optValue C p s` of phase B (projected subgradient minimization of the convex surrogate objective). Then
--   $$\operatorname{per}C\;\le\;Q\;\le\;(1+\eta)\,e^{\alpha n}\operatorname{per}C,$$
--   where $\alpha=2^{-s}$ and $\eta=\alpha/16$.
--
--   This is the minimization guarantee of Lemma 4.3 for our variant of Algorithm 2: every recorded value is an upper bound on the permanent (by the upper half of the entropy sandwich, Theorem 2.1, and the surrogate bound $U\ge\log Z$ of Theorem 3.1), and some round records a value within $(1+\eta)e^{\alpha n}$ of the permanent (by convexity of the surrogate, the gradient bounds and the bounded minimizer of Lemma 4.2).
-- source:
--   Dong–Jain, STOC 2027 #704, Lemma 4.3 and Appendix A (Algorithm 2, Lemmas A.1–A.5), for the variant DetPermanentApprox_Alg_Optimize

import Mathlib
import Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize
open DetPermanentApprox.Main

namespace DetPermanentApprox.Alg
theorem optimize_correct {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (p s : ℕ) (hs : 2 ≤ s) (hC : RoundedData C p) :
    (realMatrix C).permanent ≤ (optValue C p s : ℝ) ∧
    (optValue C p s : ℝ) ≤ (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent := by sorry
end DetPermanentApprox.Alg
