-- Prove2me | Theorems.hex_06.hex_bd.Thm_FredholmBanach_isMeagre_setOf_exists_zero_of_index_neg
-- name    : FredholmBanach.isMeagre_setOf_exists_zero_of_index_neg
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T17:44:15.267869+00:00
-- url     : https://prove2.me/theorems/06bd4fe6-154e-501a-b7d5-1b2b9a2961c2
-- title:
--   Parameters for which a $C^1$ Fredholm family of negative index has a zero form a meagre set
-- statement:
--   Let $\Lambda$, $E$, $Z$ be real Banach spaces, with $\Lambda$ and $E$ separable. Let $U\subseteq\Lambda\times E$ be open and let $F:\Lambda\times E\to Z$ be of class $C^1$ on $U$. Assume that at every zero $(p,x)\in U$ of $F$:
--
--   1. the derivative $DF(p,x):\Lambda\times E\to Z$ is onto;
--   2. the partial derivative $D_xF(p,x):E\to Z$ is a Fredholm operator of negative index, $\dim\ker D_xF(p,x)-\dim\operatorname{coker}D_xF(p,x)<0$.
--
--   Then the set
--   $$\{p\in\Lambda:\ F(p,x)=0\text{ for some }x\text{ with }(p,x)\in U\}$$
--   is meagre in $\Lambda$; in particular its complement is dense.
--
--   Role: the negative-index case of the Sard–Smale theorem. It states that a parametric Fredholm problem of negative index has no solution for a generic parameter.
--
--   **Formalization Note** Fredholm is Mathlib's `ContinuousLinearMap.IsFredholm` and the index is `FredholmBanach.index` of `FredholmBanach_Setting` ($\dim\ker-\dim(Z/\operatorname{im})$). $D_xF(p,x)$ is `(fderiv ℝ F (p, x)).comp (ContinuousLinearMap.inr ℝ Λ E)` and "onto" is `(fderiv ℝ F (p, x)).range = ⊤`. Meagre is `IsMeagre`.
-- source:
--   S. Smale, An infinite dimensional version of Sard's theorem, Amer. J. Math. 87 (1965), 861–866, Theorem 1.3; D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, § 3.2, Lemma 3.2.3 and Theorem 3.2.1

import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic

namespace FredholmBanach

open Topology

/-- Sard–Smale for negative index (Smale 1965, Theorem 1.3, in the case of negative index). Let
`Λ`, `E`, `Z` be real Banach spaces with `Λ` and `E` separable, `U ⊆ Λ × E` open and `F : Λ × E → Z`
of class `C¹` on `U`. Suppose that at every zero `(p, x) ∈ U` of `F` the derivative `DF(p, x)` is
onto and the partial derivative `D_x F(p, x) : E → Z` is Fredholm of negative index. Then the set of
parameters `p` for which `F(p, ·)` has a zero in `U` is meagre in `Λ`. -/
theorem isMeagre_setOf_exists_zero_of_index_neg
    {Λ E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U : Set (Λ × E)) (hU : IsOpen U) (F : Λ × E → Z) (hF : ContDiffOn ℝ 1 F U)
    (hreg : ∀ q ∈ U, F q = 0 →
      (fderiv ℝ F q).range = ⊤ ∧
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
        index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) :
    IsMeagre {p : Λ | ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0} := by
  sorry

end FredholmBanach
