-- Prove2me | Theorems.hex_20.hex_7f.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_ctight
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_ii_ctight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:00.879282+00:00
-- url     : https://prove2.me/theorems/207f20cc-6193-57ea-95b8-ad9e6e271448
-- title:
--   Lemma 4.4(ii): the scaled primitives $\hat E^n$ and $\hat S^n$ are C-tight
-- statement:
--   This is the consequence of Lemma 4.4(ii) of Atar and Ichiba that is used in the proofs of Lemma 4.4(iii) and Proposition 4.1(i): the centred and scaled primitive processes are C-tight.
--
--   For the $n$-th load-balancing system let
--   $$\hat E^n_i(t)=n^{-1/2}\big(E^n_i(t)-\lambda^n_it\big),\qquad \hat S^n_i(t)=n^{-1/2}\big(S^n_i(t)-\mu^n_it\big),\qquad t\ge0,\ i\in[N],$$
--   where $E^n_i$ is the Poisson arrival process of queue $i$ with rate $\lambda^n_i$ and $S^n_i$ is the potential service process (2.8) of server $i$ with rate $\mu^n_i$. Under the heavy-traffic scaling (2.9)–(2.13), each of the sequences $(\hat E^n)_n$ and $(\hat S^n)_n$ of $\mathbb R^N$-valued processes is C-tight: it is tight in $D(\mathbb R_+,\mathbb R^N)$ and every limit point has continuous paths.
--
--   In the paper this follows from Lemma 4.4(ii), the functional central limit theorem $(\hat E^n,\hat S^n)\Rightarrow(E,S)$ with Brownian limits, since a sequence converging in law to a process with continuous paths is C-tight.
--
--   **Formalization Note** C-tightness is `IsCTight`, the Jacod–Shiryaev VI.3.26 criterion with the $\ell^1$ norm.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 4.1, Lemma 4.4(ii) (p. 12) as used in the proofs of Lemma 4.4(iii) ('S^n_i are C-tight') and Proposition 4.1(i) (p. 13)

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

theorem lemma_4_4_ii_ctight {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    IsCTight S.P (Ehat S) ∧ IsCTight S.P (Shat S) := by sorry

end RankBasedSDI.LoadBalancing
