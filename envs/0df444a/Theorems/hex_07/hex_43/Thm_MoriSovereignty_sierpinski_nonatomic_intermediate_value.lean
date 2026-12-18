-- Prove2me | Theorems.hex_07.hex_43.Thm_MoriSovereignty_sierpinski_nonatomic_intermediate_value
-- name    : MoriSovereignty.sierpinski_nonatomic_intermediate_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:26:41.037222+00:00
-- url     : https://prove2.me/theorems/07435dfa-4809-572b-9c44-807387850630
-- title:
--   Sierpiński's theorem: a nonatomic finite measure takes every value in $[0,\mu(A)]$ on subsets of $A$
-- statement:
--   **Sierpiński's theorem (intermediate values of nonatomic measures).** Let $\mu$ be a finite measure on a measurable space $(S,\Sigma)$ that is nonatomic: every measurable set $A$ with $\mu(A)>0$ contains a measurable set $B$ with $0<\mu(B)<\mu(A)$. Then for every measurable set $A$ and every real number $t$ with
--
--   $$0\le t\le \mu(A)$$
--
--   there is a measurable set $B\subseteq A$ with $\mu(B)=t$.
--
--   This is the one-dimensional case of Lyapunov's convexity theorem. In the Savage setting of Mori's paper it provides events of any prescribed subjective probability, which are used to build acts inducing given lotteries (proof of Proposition 5, p. 32: an event of probability $\tfrac12$).
--
--   **Formalization Note** Nonatomicity is the platform definition `IsNonatomic` (measure-theoretic, stronger than Mathlib's `NoAtoms`); measures of sets are compared as real numbers via `Measure.real`.
-- source:
--   W. Sierpiński, Sur les fonctions d'ensemble additives et continues, Fundamenta Mathematicae 3 (1922), 240–246; used in J. Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Appendix A.6, p. 32 ("Since π_i is nonatomic, there exist acts f, g …")

import Mathlib
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

namespace MoriSovereignty

open MeasureTheory

theorem sierpinski_nonatomic_intermediate_value {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (hμ : IsNonatomic μ) (A : Set S) (hA : MeasurableSet A) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ μ.real A) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ.real B = t := by sorry

end MoriSovereignty
