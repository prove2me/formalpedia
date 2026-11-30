-- Prove2me | Theorems.hex_32.hex_97.Thm_CorrelatedAuctionComplexity_Main_MemL_pure_lip
-- name    : CorrelatedAuctionComplexity.Main.MemL.pure_lip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:50.227175+00:00
-- url     : https://prove2.me/theorems/329784ae-ceb5-58ad-ae70-3677e6d1e007
-- title:
--   Conditional utilities are Lipschitz in the profile
-- statement:
--   Let $A$ be a well-formed DFPA with $n$ bidders and bid set $B$, and let $\beta,\beta'$ be legal profiles with $|\beta_i(v)(b)-\beta'_i(v)(b)|\le\xi$ for all $i,v,b$. Then for every bidder $i$, type $v$ and bid $b$
--   $$\bigl|u_{i,v}(b;\beta)-u_{i,v}(b;\beta')\bigr|\;\le\;n\,|B|\,\xi ,$$
--   where $u_{i,v}(b;\beta)$ is the conditional expected utility of deviating to $b$.
--
--   This is the total-variation estimate behind the polynomial continuity of Nash's map.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 4.7, proof of Lemma 16 (polynomial continuity, p. 21)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem pure_lip {n : ℕ} (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β β' : A.Profile)
    (hβ : A.Legal β) (hβ' : A.Legal β') (ξ : ℝ) (hξ : ∀ i v b, |β i v b - β' i v b| ≤ ξ)
    (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    |A.pureUtility β i v b - A.pureUtility β' i v b| ≤ (n : ℝ) * (A.bids.card : ℝ) * ξ := by sorry

end CorrelatedAuctionComplexity.Main.MemL
