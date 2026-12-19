-- Prove2me | Theorems.hex_27.hex_ab.Thm_PriorAgnosticAgg_normInst_class_iff
-- name    : PriorAgnosticAgg.normInst_class_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:58:48.45342+00:00
-- url     : https://prove2.me/theorems/27ab07a6-1ece-5ee0-9637-62c1d2d4904a
-- title:
--   Normalization preserves conditional independence and Blackwell order
-- statement:
--   Let $(\Theta,\pi)$ be an instance with $\Theta=\{\theta_1\le\theta_2\}$, and let $(\Theta^\dagger,\pi^\dagger)$ be its normalization to the state space $\{0,1\}$ (Eq. (4) in the proof of Lemma 3.3). Then:
--   1. $\pi^\dagger$ is conditionally independent ($s_1\perp s_2\mid\theta$) if and only if $\pi$ is;
--   2. $\pi^\dagger$ is Blackwell-ordered (one expert's signal is sufficient for the state given both signals) if and only if $\pi$ is.
--
--   This formalizes the remark in the proof of Lemma 3.3 that "the conditional independence $s_1\perp s_2\mid\theta$ is equivalent to $s_1\perp s_2\mid\delta$ under the bijection $\theta=\theta_1+\Delta\delta$, and the signal space is unchanged". Hence the normalization maps each of the paper's classes $\Pi_{CI}$ and $\Pi_{BO}$ to itself.
--
--   **Formalization Note** Both properties depend only on the joint law of (state index, signals), which normalization leaves unchanged.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, p. 11 ('The conditional independence s1 ⊥ s2 | θ is equivalent to s1 ⊥ s2 | δ ...')

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_2e.hex_9d.Def_PriorAgnosticAgg_normInst

universe u

namespace PriorAgnosticAgg
theorem normInst_class_iff (I : Instance.{u}) :
    ((normInst I).IsCI ↔ I.IsCI) ∧ ((normInst I).IsBlackwellOrdered ↔ I.IsBlackwellOrdered) := by sorry
end PriorAgnosticAgg
