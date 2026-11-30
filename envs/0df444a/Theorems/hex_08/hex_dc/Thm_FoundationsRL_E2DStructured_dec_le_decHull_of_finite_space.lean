-- Prove2me | Theorems.hex_08.hex_dc.Thm_FoundationsRL_E2DStructured_dec_le_decHull_of_finite_space
-- name    : FoundationsRL.E2DStructured.dec_le_decHull_of_finite_space
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:24:32.942103+00:00
-- url     : https://prove2.me/theorems/08dc85bb-d647-4971-86b0-c9e94105146c
-- title:
--   For a finite decision space, no reference model exceeds $\mathrm{dec}_\gamma(\mathcal F)$
-- statement:
--   Let $\Pi$ be a finite set with any $\sigma$-algebra, and let $\mathcal F$ be a nonempty class of measurable functions $\Pi\to\mathbb R$ (possibly infinite), each attaining its maximum. Let $\gamma>0$ and let $\hat f:\Pi\to\mathbb R$ be any measurable reference model. Then
--   $$\mathrm{dec}_\gamma(\mathcal F,\hat f)\le\mathrm{dec}_\gamma(\mathcal F)=\sup_{\bar f\in\mathrm{co}(\mathcal F)}\mathrm{dec}_\gamma(\mathcal F,\bar f).$$
--
--   This is the inequality "$\le$" of Proposition 24 for a finite decision space. Here the compact player of the minimax theorem is $\Delta(\Pi)$, the probability simplex over $\Pi$, and the class $\mathcal F$ may be infinite.
--
--   **Formalization Note.** Expectations are `lintegral`s combined in `EReal` as in `decObjective`; $\mathrm{co}(\mathcal F)$ is `convexHull ℝ F`. The $\sigma$-algebra on the finite type is arbitrary.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §4.6, Proposition 24, p. 80, and Exercise 10, p. 80 (inequality (4.31) and Lemma 41), case of a finite decision space

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull

open MeasureTheory
open scoped ENNReal

namespace FoundationsRL.E2DStructured

theorem dec_le_decHull_of_finite_space {D : Type*} [MeasurableSpace D] [Finite D]
    (F : Set (D → ℝ)) (hF : IsRewardClass F) (hne : F.Nonempty)
    (γ : ℝ) (hγ : 0 < γ) (fhat : D → ℝ) (hfhat : Measurable fhat) :
    dec γ F fhat ≤ decHull γ F := by sorry

end FoundationsRL.E2DStructured
