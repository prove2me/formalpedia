-- Prove2me | Theorems.hex_00.hex_50.Thm_TCS500_Atlas_TCS6567
-- name    : TCS500.Atlas.TCS6567
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.080482+00:00
-- url     : https://prove2.me/theorems/005089b9-b39e-5488-a0fd-4677ce03f818
-- title:
--   Simple stochastic games in polynomial time (TCS-6567)
-- statement:
--   Is there a deterministic polynomial-time decider that, given a finite simple stochastic game $G$, start vertex $s$ and binary rational $r\in[0,1]$, accepts exactly when $v_G(s)>r$? Here $v_G(s)=\sup_\sigma\inf_\tau\Pr_s^{\sigma,\tau}[\text{eventually reach sink }1]$. Time is measured in the total encoded bit length of the game, start vertex and threshold.
--
--   The vertices are partitioned into Max, Min, random, and two distinct terminal sinks 0 and 1. Every nonterminal vertex has two listed successor slots; slots may have the same successor. At a Max or Min vertex its owner chooses a slot. At a random vertex each slot is chosen with probability $1/2$, independently at each visit. Both players observe the complete finite history and the current vertex. Strategies may use history and private randomness; there is no bound on play length. Reaching 1 gives Max payoff one; reaching 0, or playing forever without reaching 1, gives payoff zero. Min minimizes the same expected payoff that Max maximizes. No promise of almost-sure termination is imposed. All vertices, ownership labels and successor indices are explicit; $r=a/b$ is exact with binary integers $0\le a\le b$ and $b>0$. Equality $v_{G}(s)=r$ is a NO instance. The algorithm is an ordinary uniform deterministic Turing algorithm; its polynomial bound has universal constants independent of the game and threshold. Use the [explicit encoding convention](https://vaclavrozhon.github.io/atlas/definitions.html#encoding).
--
--   Prove that the exact threshold language $\{(G,s,r):v_{G}(s)>r\}$ belongs to P, or prove that it does not. The polynomial-time algorithm must handle arbitrary finite games, including nonterminating plays, and reject equality to the threshold.
-- source:
--   TCS-6567, Simple stochastic games in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6567. Anne Condon The Complexity of Stochastic Games, Information and Computation 96(2):203–224; DOI 10.1016/0890-5401(92)90048-K; game values and NP∩coNP membership https://www.sciencedirect.com/science/article/pii/089054019290048K. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean (AtlasA.TCS6567).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6567 :
    AtlasA.TCS6567 := by sorry
