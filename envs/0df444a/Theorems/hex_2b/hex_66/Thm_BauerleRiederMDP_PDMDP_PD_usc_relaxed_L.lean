-- Prove2me | Theorems.hex_2b.hex_66.Thm_BauerleRiederMDP_PDMDP_PD_usc_relaxed_L
-- name    : BauerleRiederMDP.PDMDP.PD.usc_relaxed_L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:47:52.669333+00:00
-- url     : https://prove2.me/theorems/2b660a28-2315-46d0-bc06-068728e6ce13
-- title:
--   Lemma 8.2.5: $(x,\alpha)\mapsto (Lv)(x,\alpha)$ is upper semicontinuous on $E\times R$
-- statement:
--   Suppose the Piecewise Deterministic Markov Decision Process has a continuous upper bounding function $b$ and the continuity and compactness assumptions hold (with $U$ compact metrizable and $E$ metrizable, second countable). Let $v\in\mathbb B_b^+$ be upper semicontinuous. Then the map
--   $$
--   (x,\alpha)\ \mapsto\ (Lv)(x,\alpha)=r'(x,\alpha)+\int v(z)\,Q'(dz\mid x,\alpha)
--   $$
--   of the embedded model with relaxed controls is upper semicontinuous on $E\times R$, where the space $R$ of relaxed controls carries the Young topology and
--   $$
--   r'(x,\alpha)=\int_0^\infty e^{-(\beta+\lambda)t}\int_U r(\varphi^\alpha_t(x),u)\,\alpha_t(du)\,dt,\qquad Q'(B\mid x,\alpha)=\lambda\int_0^\infty e^{-(\beta+\lambda)t}\int_U Q(B\mid\varphi^\alpha_t(x),u)\,\alpha_t(du)\,dt .
--   $$
--
--   This is the continuity property that, together with the compactness of $R$, makes the existence theory of Chapter 7 applicable to the relaxed embedded model (Theorem 8.2.6).
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), Lemma 8.2.5, p.252 (PDF 263); Bäuerle & Rieder, Optimal control of piecewise deterministic Markov processes with finite time horizon (2010), https://publikationen.bibliothek.kit.edu/1000032908, Lemma 1

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)

namespace BauerleRiederMDP.PDMDP.PD

theorem usc_relaxed_L {E U : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace U]
    [CompactSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    (M : JumpModel E U) (b : E → ℝ) (hb_cont : Continuous b) (hb : M.IsUpperBounding b)
    (hcc : M.ContinuityCompactness b) (v : E → EReal) (hv : v ∈ IBbPlus b)
    (hvu : UpperSemicontinuous v) :
    UpperSemicontinuous fun p : E × RelaxedControl U => M.relaxedStage.L v p.1 p.2 := by sorry

end BauerleRiederMDP.PDMDP.PD
