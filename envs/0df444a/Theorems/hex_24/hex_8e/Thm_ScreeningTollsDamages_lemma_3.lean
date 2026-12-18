-- Prove2me | Theorems.hex_24.hex_8e.Thm_ScreeningTollsDamages_lemma_3
-- name    : ScreeningTollsDamages.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:16.40636+00:00
-- url     : https://prove2.me/theorems/248e53b8-4848-59de-93b3-80ce6359866f
-- title:
--   Lemma 3 — $(z, U_A)$ is feasible iff (i) monotone $[0,1]$-valued $U_A'$, $U_A'/z'$, (ii) one-sided derivatives of $z$, (iii) supply (S′), (iv) regularity
-- statement:
--   Suppose Assumptions 1 and 2 hold, $s_A, s_B > 0$, $s_A + s_B \le 1$. Let $z : [\underline a, \bar a] \to [\underline b, 1]$ be a boundary ($\underline b = z(\underline a)$, Section 6's normalization $\bar b = 1$) and $U_A$ a candidate A-indirect utility with $U_A(0) = 0$ whose participation cutoff is $\underline a$. Then $(z, U_A)$ is feasible if and only if: (i) $U_A'$ and $U_A'/z'$ are non-decreasing and take values in $[0,1]$; (ii) $z$ has finite, strictly positive one-sided derivatives at every $a \in (\underline a, \bar a)$ and a finite, strictly positive left derivative at $\bar a$; (iii) the supply constraint (S′) holds: $\int_{\underline a}^1 \int_0^{\hat z(a)} f(a,v)\,dv\,da \le s_A$ and $\int_{\underline b}^1 \int_0^{\hat z^{-1}(b)} f(v,b)\,dv\,db \le s_B$; (iv) $U_A'$ and $U_A'/z'$ are piecewise continuously differentiable and $z$ is piecewise twice continuously differentiable. Derivatives of $U_A$ and $z$ are right derivatives; (i) includes that $U_A$ is continuous on $[0,1]$ and right differentiable on $[0,1)$.
--
--   Differences from the source:
--   - reading: a boundary z : [a̲, ā] → [b̲, b̄] → the boundary with the normalization b̄ = 1 bound as a hypothesis; reason: Section 6 assumes b̄ = 1 without loss of generality (p. 21, by exchanging the roles of the goods); ẑ = 1 above ā presupposes it
--   - reading: the pair (z, U_A) → z a boundary on [a̲, ā] with b̲ = z(a̲); U_A with U_A(0) = 0 and a̲ = sup{a ∈ [0,1] : U_A(a) = 0}; reason: (i)-(iv) constrain only derivatives: without these, U_A + 1, or a U_A that stays 0 beyond a̲, satisfies (i)-(iv) without being the indirect utility of a mechanism with boundary z; every A-indirect utility has U_A(0) = 0 (tolls are nonnegative, p. 10) and its boundary starts at its cutoff (Definition 1, p. 10); the proof (C.7) uses exactly these properties
--   - encoding: U_A′ and U_A′/z′, with one-sided derivatives at kinks → right derivatives; U_A continuous on [0,1] and right differentiable on [0,1); monotonicity and [0,1] bounds of U_A′₊ on [0,1) and of U_A′₊/z′₊ on (a̲, ā); (iv) for the right-derivative functions; reason: Appendix C (p. 38): U_A is convex and its one-sided derivatives are limits of the derivative; the right derivative of a convex function exists on [0,1) and equals U_A′ where U_A′ exists
--   - encoding: ẑ⁻¹ the generalized inverse; Assumption 2 on the mechanism → ẑ⁻¹(b) = sup{a ∈ [0,1] : ẑ(a) ≤ b}; Assumption 2 is part of the definition of a feasible pair; reason: on (b̲, 1) this is z⁻¹; the remaining values form a null set of b
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 3, p. 22

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf
import Definitions.hex_db.hex_9a.Def_ScreeningTollsDamages_FeasiblePair

namespace ScreeningTollsDamages

/-- **Lemma 3** (arXiv:2508.04456v6, Lemma 3, p. 22). Suppose Assumptions 1 and 2 hold. Then the
pair `(z, U_A)` is feasible if and only if
(i) `U_A′` and `U_A′/z′` are non-decreasing and take values in `[0, 1]`;
(ii) the boundary `z` has finite, strictly positive one-sided derivatives at every
`a ∈ (a̲, ā)`, and a finite, strictly positive left derivative at `ā`;
(iii) the supply constraint (S′) holds:
`∫_{a̲}^1 ∫_0^{ẑ(a)} f(a, v) dv da ≤ s_A`, `∫_{b̲}^1 ∫_0^{ẑ⁻¹(b)} f(v, b) dv db ≤ s_B`;
(iv) `U_A′` and `U_A′/z′` are piecewise continuously differentiable, and `z` is piecewise twice
continuously differentiable.

**Formalization Note** `z : [a̲, ā] → [b̲, 1]` is a boundary (Definition 1) with Section 6's
normalization `b̄ = 1` (p. 21), `b̲ = z(a̲)`; `U_A` is a candidate A-indirect utility: `U_A(0) = 0`
(as for every A-indirect utility, tolls being nonnegative) and `a̲` is its participation cutoff
`sup{a ∈ [0, 1] : U_A(a) = 0}`. Derivatives of `U_A` and `z` are read as right derivatives (they
exist at every point; at kinks the source's one-sided derivatives are limits, Appendix C, p. 38):
(i) asks `U_A` to be continuous and right differentiable on `[0, 1)` with non-decreasing
`[0, 1]`-valued right derivative, and `U_A′₊/z′₊` non-decreasing and `[0, 1]`-valued on
`(a̲, ā)`. Assumption 2 is part of the definition of a feasible pair. -/
theorem lemma_3 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (alo ahi : ℝ) (z UA : ℝ → ℝ) (hz : IsBoundary alo (z alo) ahi 1 z) (hUA0 : UA 0 = 0)
    (halo : alo = sSup {a | a ∈ Set.Icc (0 : ℝ) 1 ∧ UA a = 0}) :
    FeasiblePair f sA sB alo ahi z UA ↔
      -- (i)
      ((ContinuousOn UA (Set.Icc 0 1) ∧
          (∀ a ∈ Set.Ico (0 : ℝ) 1, DifferentiableWithinAt ℝ UA (Set.Ici a) a) ∧
          MonotoneOn (rderiv UA) (Set.Ico 0 1) ∧
          (∀ a ∈ Set.Ico (0 : ℝ) 1, rderiv UA a ∈ Set.Icc (0 : ℝ) 1) ∧
          MonotoneOn (fun a => rderiv UA a / rderiv z a) (Set.Ioo alo ahi) ∧
          (∀ a ∈ Set.Ioo alo ahi, rderiv UA a / rderiv z a ∈ Set.Icc (0 : ℝ) 1)) ∧
        -- (ii)
        ((∀ a ∈ Set.Ioo alo ahi,
            (∃ d : ℝ, 0 < d ∧ HasDerivWithinAt z d (Set.Ici a) a) ∧
              ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt z d (Set.Iic a) a) ∧
          ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt z d (Set.Iic ahi) ahi) ∧
        -- (iii)
        ((∫ a in alo..1, ∫ v in (0 : ℝ)..(zhat alo ahi z a), f a v) ≤ sA ∧
          (∫ b in (z alo)..1, ∫ v in (0 : ℝ)..(zhatInv alo ahi z b), f v b) ≤ sB) ∧
        -- (iv)
        (PiecewiseCkOn 1 (rderiv UA) 0 1 ∧
          PiecewiseCkOn 1 (fun a => rderiv UA a / rderiv z a) alo ahi ∧
          PiecewiseCkOn 2 z alo ahi)) := by sorry

end ScreeningTollsDamages
