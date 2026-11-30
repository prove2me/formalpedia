-- Prove2me | Theorems.hex_12.hex_5d.Thm_CorrelatedAuctionComplexity_Main_MemL_uQ_eq
-- name    : CorrelatedAuctionComplexity.Main.MemL.uQ_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:45.85919+00:00
-- url     : https://prove2.me/theorems/125db7dd-6dc0-5f7b-8b32-7f6ad6d2419a
-- title:
--   Exact list-level utilities equal the conditional expected utilities
-- statement:
--   Let $s$ encode a well-formed DFPA $A$, and let $\sigma$ be a coordinate vector whose profile $\beta$ is legal (every $\beta_i(v)$ is a lottery and puts no mass on bids above $v$). Then for every bidder $i$, type $v$ and bid $b$ the list-level utility equals the conditional expected utility of $i$ with value $v$ when deviating to the pure bid $b$:
--   $$u^{\mathrm{list}}_{i,v}(b)=\mathbb E\bigl[u_i(b,\mathbf b_{-i};v_i)\,\big|\,v_i=v\bigr],$$
--   where the other bidders' bids are drawn independently from $\beta_j(v_j)$ given the joint value vector drawn from the prior conditioned on $v_i=v$.
--
--   This is the correctness half of Lemma 15: the dynamic program $D_{r,k}=\ell_rD_{r-1,k}+t_rD_{r-1,k-1}$ computes the probability that exactly $k$ opponents tie at $b$ while none bids higher, and the item is shared equally among tied highest bidders.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Lemma 15 (p. 19–20)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem uQ_eq (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) (hleg : A.Legal (A.realProfile (pOfL A σ))) (i : Fin n)
    (v : A.TypeAt i) (b : A.Bid) :
    ((uQ (nsOf s) (clonesL (nsOf s)) σ i.val v.val b.val : ℚ) : ℝ) =
      A.pureUtility (A.realProfile (pOfL A σ)) i v b := by sorry

end CorrelatedAuctionComplexity.Main.MemL
