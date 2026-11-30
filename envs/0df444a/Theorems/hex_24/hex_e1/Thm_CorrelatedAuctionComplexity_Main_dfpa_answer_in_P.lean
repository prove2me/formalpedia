-- Prove2me | Theorems.hex_24.hex_e1.Thm_CorrelatedAuctionComplexity_Main_dfpa_answer_in_P
-- name    : CorrelatedAuctionComplexity.Main.dfpa_answer_in_P
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:06.640756+00:00
-- url     : https://prove2.me/theorems/24e16d5a-a911-51d8-9bbd-633d021b9926
-- title:
--   Approximate MBNE answers of a DFPA are polynomial-time checkable
-- statement:
--   For every fixed rational $\varepsilon>0$, the answer relation of the DFPA search problem is decidable in polynomial time: given an instance record $s$ and a candidate record $t$, one can decide on a Cook machine, in time polynomial in $|s|+|t|$, whether $|t|$ is within the witness bound, $s$ encodes a well-formed DFPA $A$ with values and bids in $[0,1]$, $t$ encodes a rational profile $\beta$ of $A$, and $\beta$ is an $\varepsilon$-approximate mixed Bayes–Nash equilibrium:
--   $$U_i(\beta_i,\beta_{-i};v_i)\ge U_i(b,\beta_{-i};v_i)-\varepsilon\quad(i,\ v_i\in V_i,\ b\in B).$$
--
--   The key ingredient is the exact rational computation of the conditional expected utilities by the tie-counting dynamic program of Lemma 15, applied to each prior atom.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Lemma 15 (polynomial-time expected utilities, dynamic program for ties) and Definition 3

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.dfpa_answer_in_P (ε : ℚ) (hε : 0 < ε) :
    CookPvsNP.checkLang (CorrelatedAuctionComplexity.Main.dAuctionSearch ε).answer ∈
      CookPvsNP.P (Option (Bool ⊕ Bool)) := by sorry
