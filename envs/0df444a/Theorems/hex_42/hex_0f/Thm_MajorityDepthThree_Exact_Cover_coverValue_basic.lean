-- Prove2me | Theorems.hex_42.hex_0f.Thm_MajorityDepthThree_Exact_Cover_coverValue_basic
-- name    : MajorityDepthThree.Exact.Cover.coverValue_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:35.6078+00:00
-- url     : https://prove2.me/theorems/420f1709-9a41-5e0e-8e70-7336a008c9c9
-- title:
--   Basic properties of the covering value
-- statement:
--   For every finite family $\mathcal A$ of finite sets, with $r=\sqrt{3/2}/2$ and $q=\sqrt{2/3}$:
--
--   1. $C_{\mathcal A}(r,q)\ge0$;
--   2. for every feasible weight $f$ (nonnegative on $\mathcal A$ with $\sum_{U\in\mathcal A,U\subseteq S}f(U)q^{|S|-|U|}\ge1$ for all $S\in\mathcal A$) one has $C_{\mathcal A}(r,q)\le\sum_{U\in\mathcal A}f(U)r^{|U|}$;
--   3. $$C_{\mathcal A}(r,q)\le\sum_{U\in\mathcal A}r^{|U|}.$$
--
--   The last bound comes from the feasible weight $f\equiv1$ (Section 4.1, after (P)); in particular the covering value of the empty family is $0$.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.12, covering LP (P) and the feasibility of f=1

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem coverValue_basic {α : Type} [DecidableEq α] (A : Family α) :
    0 ≤ coverValue A r q ∧
    (∀ f : Weight α, CoverFeasible A q f → coverValue A r q ≤ cost A r f) ∧
    coverValue A r q ≤ ∑ U ∈ A, r ^ U.card := by sorry

end MajorityDepthThree.Exact.Cover
