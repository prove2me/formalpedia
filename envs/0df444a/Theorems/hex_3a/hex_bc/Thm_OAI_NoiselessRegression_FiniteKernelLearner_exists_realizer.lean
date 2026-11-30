-- Prove2me | Theorems.hex_3a.hex_bc.Thm_OAI_NoiselessRegression_FiniteKernelLearner_exists_realizer
-- name    : OAI.NoiselessRegression.FiniteKernelLearner.exists_realizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:32:58.562502+00:00
-- url     : https://prove2.me/theorems/3abc8c35-79ef-41c6-a15c-8ded34728616
-- title:
--   Finite kernel learners with Borel rules admit coin realizers
-- statement:
--   A finite kernel learner with $M$ bits of memory and horizon $T$ consists of an initial law on $\{\text{stop},\text{continue}\}\times\mathrm{State}$, transition kernels $K_t(j,\mathrm{obs})$ on the same set, and output laws $K^{\mathrm{out}}_t(j)$ on the unit sphere of $\mathbb R^d$, where $|\mathrm{State}|=2^M$. A realizer represents these kernels by measurable maps of a uniform coin $u\in[0,1]$, so that the law of $\phi_t(j,\mathrm{obs},u)$ is $K_t(j,\mathrm{obs})$ and the law of $g_t(j,u)$ is $K^{\mathrm{out}}_t(j)$. If every transition kernel $\mathrm{obs}\mapsto K_t(j,\mathrm{obs})$ is measurable (Borel rules), then $K$ admits a realizer: there are maps $\phi_t$ and $g_t$ with $(j,\mathrm{obs},u)\mapsto\phi_t(j,\mathrm{obs},u)$ jointly measurable in $(\mathrm{obs},u)$, $g_t(j,\cdot)$ measurable, and
--   $$
--   \mathrm{Law}_u\,\phi_t(j,\mathrm{obs},u)=K_t(j,\mathrm{obs}),\qquad\mathrm{Law}_u\,g_t(j,u)=K^{\mathrm{out}}_t(j).
--   $$
--
--   So randomized kernels can be simulated by deterministic rules fed with uniform coins.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/ProjectionMoments/Realization.lean#L22-L37

import Mathlib
import Definitions.hex_14.hex_c4.Def_ProjectionMoments
import Definitions.hex_c6.hex_d9.Def_OAI_Probability_GaussianRegression_Model
import Definitions.hex_af.hex_0d.Def_OAI_Probability_GaussianRegression_Nets__ProjectionMoments
import Definitions.hex_2d.hex_2d.Def_OAI_Probability_GaussianRegression_Gram__ProjectionMoments
import Definitions.hex_15.hex_f1.Def_OAI_Probability_GaussianRegression_ReplicaMoments__ProjectionMoments
import Definitions.hex_dd.hex_73.Def_OAI_Probability_GaussianRegression_Smoothing__ProjectionMoments
import Definitions.hex_4c.hex_f6.Def_OAI_Probability_GaussianRegression_Projection__ProjectionMoments
import Definitions.hex_94.hex_84.Def_OAI_Probability_GaussianRegression_Support__ProjectionMoments
import Definitions.hex_2f.hex_2b.Def_OAI_Probability_GaussianRegression_Blocks__ProjectionMoments
import Definitions.hex_b8.hex_1b.Def_OAI_Probability_GaussianRegression_Sphere__ProjectionMoments
import Definitions.hex_2b.hex_d9.Def_OAI_Probability_GaussianRegression_Stream__ProjectionMoments
import Definitions.hex_f6.hex_db.Def_OAI_Probability_GaussianRegression_Caps__ProjectionMoments
import Definitions.hex_bd.hex_56.Def_OAI_Probability_GaussianRegression_Execution__ProjectionMoments
import Definitions.hex_ba.hex_20.Def_OAI_Probability_GaussianRegression_Rotational__ProjectionMoments
import Definitions.hex_57.hex_1d.Def_OAI_Probability_ProjectionMoments_Graph
import Definitions.hex_6b.hex_32.Def_OAI_Probability_ProjectionMoments_Frames
import Definitions.hex_47.hex_b0.Def_OAI_Probability_ProjectionMoments_SphereDensity
import Definitions.hex_7d.hex_e1.Def_OAI_Probability_ProjectionMoments_FrameMoments
import Definitions.hex_fb.hex_c4.Def_OAI_Probability_ProjectionMoments_RieszPotential
import Definitions.hex_c8.hex_6f.Def_OAI_Probability_ProjectionMoments_Polar
import Definitions.hex_a5.hex_6f.Def_OAI_Probability_ProjectionMoments_BallMoments
import Definitions.hex_87.hex_f4.Def_OAI_Probability_ProjectionMoments_CapTests
import Definitions.hex_bc.hex_ba.Def_OAI_Probability_ProjectionMoments_CapDuality
import Definitions.hex_d2.hex_0d.Def_OAI_Probability_ProjectionMoments_WeightedCover
import Definitions.hex_10.hex_85.Def_OAI_Probability_ProjectionMoments_Stopping
import Definitions.hex_56.hex_1f.Def_OAI_Probability_ProjectionMoments_BorelRules
import Definitions.hex_8f.hex_f4.Def_OAI_Probability_ProjectionMoments_Kernels
import Definitions.hex_59.hex_64.Def_OAI_Probability_ProjectionMoments_Realization

open OAI OAI.NoiselessRegression OAI.NoiselessRegression.FiniteKernelLearner
open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped ENNReal NNReal RealInnerProductSpace
open Learner
variable {d M T : ℕ}

theorem OAI.NoiselessRegression.FiniteKernelLearner.exists_realizer (K : FiniteKernelLearner d M T) (hK : K.BorelRules) : Nonempty K.Realizer := by sorry
