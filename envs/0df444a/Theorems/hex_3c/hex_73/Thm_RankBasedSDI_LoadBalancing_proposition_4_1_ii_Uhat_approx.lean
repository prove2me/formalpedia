-- Prove2me | Theorems.hex_3c.hex_73.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_Uhat_approx
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_Uhat_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:24:08.184855+00:00
-- url     : https://prove2.me/theorems/3c7393e8-114f-5300-845c-ef293952ddb1
-- title:
--   Prop 4.1(ii): $\hat U^n$ minus its continuous-mapping proxy vanishes u.o.c. in probability
-- statement:
--   **The centred netput $\hat U^n$ is asymptotically the continuous-mapping input.**
--
--   Assume heavy traffic and $(\mathrm{IC}_0)$. For the $n$-th system let
--
--   $$
--   \hat U^n_i(t)=\hat X^n_i(0-)+\hat E^n_i(t)+\hat A^n_i(t)-\hat S^n_i\big(T^n_i(t)\big)+\hat m^n_it
--   $$
--
--   be the process (4.8) with $(\hat X^n_i,\hat L^n_i)=\Gamma(\hat U^n_i)$, and let
--
--   $$
--   \tilde U^n_i(t)=\hat X^n_i(0)+\hat E^n_i(t)-\hat S^n_i(t)+m_it+\hat P^{\#,n}_i(t),\qquad m_i=\hat\lambda_i-\hat\mu_i .
--   $$
--
--   Then $\hat U^n-\tilde U^n\to0$ uniformly on compact time intervals in probability: for every $t\ge0$ and $\varepsilon>0$,
--
--   $$
--   P\Big(\sup_{0\le s\le t}\ \sum_{i}\big|\hat U^n_i(s)-\tilde U^n_i(s)\big|\ge\varepsilon\Big)\longrightarrow0 .
--   $$
--
--   The difference is
--
--   $$
--   \big(\hat X^n_i(0-)-\hat X^n_i(0)\big)+\hat M^n_i+\big(\hat P^n_i-\hat P^{\#,n}_i\big)-\big(\hat S^n_i(T^n_i)-\hat S^n_i\big)+(\hat m^n_i-m_i)t ,
--   $$
--
--   and the proof of Proposition 4.1(ii) of Atar–Ichiba shows that each of these terms vanishes. The terms are handled as follows: $\hat M^n\to0$ (Lemma 4.4(iii)); $\hat P^n-\hat P^{\#,n}\to0$ by (2.10); $T^n_i\to\iota$ together with $C$-tightness of $\hat S^n_i$ gives $\hat S^n_i(T^n_i)-\hat S^n_i\to0$; $\hat m^n\to m$ by (2.9) and (2.11); and the initial jump is at most $n^{-1/2}$. This is the input to the identity $(X_i,L_i)=\Gamma(U_i)$ for the limit.
--
--   **Formalization Note** Uniform convergence on compacts in probability is the mission's `UocInProb`, with the $\ell^1$ norm over coordinates.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii), first paragraph (recall (39); P̂−P̂#→0; T→ι; Ŝ(T)−Ŝ→0), with (4.8) and Lemma 4.4(iii)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem proposition_4_1_ii_Uhat_approx {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    UocInProb S.P (fun n ω t i => Uhat H n ω t i - (Xhat S n ω 0 i + Ehat S n ω t i -
      Shat S n ω t i + driftM H i * t + PhatSharp H n ω t i)) (fun _ _ => 0) := by sorry

end RankBasedSDI.LoadBalancing
