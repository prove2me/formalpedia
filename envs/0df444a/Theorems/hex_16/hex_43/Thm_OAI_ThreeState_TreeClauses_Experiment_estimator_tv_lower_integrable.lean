-- Prove2me | Theorems.hex_16.hex_43.Thm_OAI_ThreeState_TreeClauses_Experiment_estimator_tv_lower_integrable
-- name    : OAI.ThreeState.TreeClauses.Experiment.estimator_tv_lower_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T20:15:13.271567+00:00
-- url     : https://prove2.me/theorems/16436690-c433-4df1-b787-05e7ee62126d
-- title:
--   A square-integrable statistic correlated with spin $0$ forces posterior advantage at least $1/(3C)$
-- statement:
--   Let $\alpha$ be a countable type with measurable singletons and $p=(p_0,p_1,p_2)$ three discrete laws on $\alpha$, with uniform mixture $\bar p=\frac13\sum_ip_i$. Let $m(a)$ be the posterior message ($m_i(a)=p_i(a)/\bar p(a)$, or $(1,1,1)$ if $\bar p(a)=0$), $\nu$ the law of $m(a)$ under $a\sim\bar p$, and $\mathrm{tv}(m)=\frac16\sum_i|m_i-1|$.
--
--   Let $f:\alpha\to\mathbb{R}$ be such that $f^2$ is integrable under each $p_i$, and let $C>0$. Assume
--   $$
--   \mathbb{E}_{\bar p}[f]=0,\qquad \mathbb{E}_{p_0}[f]=2,\qquad \mathbb{E}_{\bar p}[f^2]\le C .
--   $$
--   Then
--   $$
--   \int\mathrm{tv}\,d\nu\ \ge\ \frac{1}{3C}.
--   $$
--
--   This is the second-moment lower bound on the reconstruction advantage for unbounded statistics. It is needed for Galton–Watson trees with unbounded offspring, where the boundary statistic is not bounded.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/ThreeStateClauses/CountableStatistics.lean#L95-L139

import Mathlib
import Definitions.hex_32.hex_b4.Def_ThreeStateTreeClauses
import Definitions.hex_bd.hex_a2.Def_OAI_Probability_ThreeStateClauses_RadialAlgebra
import Definitions.hex_58.hex_1b.Def_OAI_Probability_ThreeStateClauses_PosteriorLaw
import Definitions.hex_b5.hex_79.Def_OAI_Probability_ThreeStateClauses_DiscreteLaw
import Definitions.hex_b1.hex_3e.Def_OAI_Probability_ThreeStateClauses_Products
import Definitions.hex_51.hex_c0.Def_OAI_Probability_ThreeStateClauses_Degradation
import Definitions.hex_09.hex_66.Def_OAI_Probability_ThreeStateClauses_RegularLaw
import Definitions.hex_4e.hex_b0.Def_OAI_Probability_ThreeStateClauses_BranchMoments
import Definitions.hex_be.hex_ab.Def_OAI_Probability_ThreeStateClauses_CompactLimits
import Definitions.hex_4e.hex_05.Def_OAI_Probability_ThreeStateClauses_RegularStatistics
import Definitions.hex_3d.hex_cf.Def_OAI_Probability_ThreeStateClauses_InformationLoss
import Definitions.hex_9d.hex_ba.Def_OAI_Probability_ThreeStateClauses_RegularReconstruction
import Definitions.hex_94.hex_96.Def_OAI_Probability_ThreeStateClauses_ObservedMixtures
import Definitions.hex_6d.hex_6a.Def_OAI_Probability_ThreeStateClauses_OffspringLaws

open OAI OAI.ThreeState OAI.ThreeState.TreeClauses OAI.ThreeState.TreeClauses.Experiment
open scoped BigOperators ENNReal NNReal Topology
open Filter
open Set MeasureTheory
open scoped BigOperators
open ThreeState.TreeClauses.Radial
variable {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

theorem OAI.ThreeState.TreeClauses.Experiment.estimator_tv_lower_integrable (p : Spin → PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ i, Integrable (fun a ↦ f a^2) (p i).toMeasure) (hC : 0 < C)
    (hzero : (∫ a, f a ∂(discreteMarginal p).toMeasure) = 0)
    (hroot : (∫ a, f a ∂(p 0).toMeasure) = 2)
    (hsecond : (∫ a, f a^2 ∂(discreteMarginal p).toMeasure) ≤ C) :
    1/(3*C) ≤ ∫ m, tvMessage m ∂(discreteProbability p).toMeasure := by sorry
