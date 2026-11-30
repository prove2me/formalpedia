-- Prove2me | Theorems.hex_24.hex_4a.Thm_FeinbergLiang_ACOE_KConvex_sS
-- name    : FeinbergLiang.ACOE.KConvex_sS
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:23.11028+00:00
-- url     : https://prove2.me/theorems/244a6af3-764b-4132-926f-e645c5d942c7
-- title:
--   Structure of a coercive continuous K-convex function ((s,S) lemma)
-- statement:
--   Let $K\ge0$ and let $G:\mathbb R\to\mathbb R$ be continuous, $K$-convex, with $G(x)\to\infty$ as $|x|\to\infty$. Let $S$ be a global minimizer of $G$ and
--
--   $$s=\inf\{x\le S: G(x)\le K+G(S)\}.$$
--
--   Then the defining set is bounded below, $s\le S$, $G(s)=K+G(S)$, $G(x)>K+G(S)$ for $x<s$, and for every $x\ge s$ and $y\ge x$, $G(x)\le K+G(y)$.
--
--   This is the classical lemma (Scarf 1960) behind the optimality of $(s,S)$ policies, in the form (4.5)–(4.6) of Feinberg–Liang 2022.
-- source:
--   Feinberg–Liang 2022, (4.5)–(4.6) and Corollary 4.8 proof; Scarf 1960; Bertsekas, DP Vol. I, Lemma 4.2.1 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem KConvex_sS (K : ℝ) (hK : 0 ≤ K) (G : ℝ → ℝ) (hG : KConvex K G) (hGc : Continuous G)
    (hcoer : Tendsto G (cocompact ℝ) atTop) (S : ℝ) (hS : ∀ x, G S ≤ G x) :
    BddBelow {x : ℝ | x ≤ S ∧ G x ≤ K + G S} ∧
    sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S} ≤ S ∧
    G (sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S}) = K + G S ∧
    (∀ x, x < sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S} → K + G S < G x) ∧
    (∀ x, sInf {x : ℝ | x ≤ S ∧ G x ≤ K + G S} ≤ x → ∀ y, x ≤ y → G x ≤ K + G y) := by sorry

end FeinbergLiang.ACOE
