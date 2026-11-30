-- Prove2me | Theorems.hex_2d.hex_0e.Thm_MSCAlg_coreZ_correct
-- name    : MSCAlg.coreZ_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:48.640157+00:00
-- url     : https://prove2.me/theorems/2d0efdab-e4d7-5fc7-ae54-d90985a30cb5
-- title:
--   Correctness of the counting program for Theorem 1.4
-- statement:
--   Correctness of the explicit counting program (proof of Theorem 1.4, pp. 17–18).
--
--   Let $q\ge 3$, let $\Phi$ be a positive $q$-spin instance on $n\ge 1$ vertices with all vertices active, and let $\varepsilon\in\mathbb Q$. Write $R=c_R\,s(n,\varepsilon)$ for the recursion depth and $P=c_P\,s(n,\varepsilon)+3$ for the precision, where $s(n,\varepsilon)$ is the size parameter. Suppose the padding budget $p$ satisfies
--
--   $$
--   n\,q^{2r}\,\mathrm{SAW}_{\max}(\Phi,r)\le p\qquad\text{for all } r\le R .
--   $$
--
--   Then the list program $\mathrm{coreZ}$ run on the raw data of $(\Phi,\varepsilon)$ with budget $p$ returns exactly the paper's estimate
--
--   $$
--   \widehat Z=w(\sigma_0)\prod_{j=1}^{n}\Big(\min_{z\in P_R(\Phi^{(j)},j)} z_{0}\Big)^{-1},
--   $$
--
--   where $\Phi^{(j)}$ is $\Phi$ with the vertices before $j$ pinned to spin $0$ and $P_R$ is the polytope of Definition 4.1.
--
--   The statement says that the level-by-level computation tree, the exact enumeration of candidate extreme points of the ratio polytopes, and the rounding all agree with the mathematical recursion, and that no level is truncated.
-- source:
--   Li–Yang, Spatial Mixing and Deterministic Approximate Counting of Multi-spin Systems beyond Bounded Degree Graphs, proof of Theorem 1.4 (pp. 17-18)

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine

theorem coreZ_correct (q : ℕ) (hq : 3 ≤ q) (cR cP : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (Φ : Instance n q ℚ) (hact : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (ε : ℚ) (pad : ℕ)
    (hpad : ∀ r ≤ depthOf cR n ε, n * q ^ (2 * r) * sawMax Φ r ≤ pad) :
    (coreZ q cR cP (rawOf Φ ε) pad : ℝ) = zhatMath cR cP ⟨0, by omega⟩ Φ ε := by sorry

end MSCAlg
