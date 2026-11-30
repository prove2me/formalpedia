-- Prove2me | Theorems.hex_41.hex_84.Thm_CorrelatedAuctionComplexity_Main_hard_hdfpa_solution
-- name    : CorrelatedAuctionComplexity.Main.hard_hdfpa_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:02.371097+00:00
-- url     : https://prove2.me/theorems/41843f7d-c205-4f59-9c30-065c18a872ce
-- title:
--   Equilibria of the circuit HDFPA solve the generalized circuit (Section 4.6)
-- statement:
--   Let $C=(V,\mathcal T)$ be a well-formed simplified generalized circuit with $n\ge1$ nodes and SUM/NOT gates in which every node is an input of at most two gates, and let $H$ be the HDFPA built from $C$ in Section 4.2: an output bidder $y_u$ (value $4$) and an input bidder $x_u$ (value $2$) for every node, a COPY gadget from $y_u$ to $x_u$ with weights multiplied by $\Lambda=40$, and a SUM or NOT gadget for every gate, with helpers of value $3$ and $0$-anchors of value $1/2$; bids are $\{0,1\}$.
--
--   Let $\eta\ge0$ and let $p$ be a legal binary profile ($p(x)$ is the probability that bidder $x$ bids $1$) which is an $\eta$-NE of $H$. Then $(p(y_u))_{u\in V}$ is a $6000\eta$-approximate solution of $C$:
--   $$p(y_w)=\min\big(p(y_u)+p(y_v),1\big)\pm 6000\eta\quad\text{and}\quad p(y_w)=1-p(y_u)\pm6000\eta$$
--   for every SUM gate $(u,v,w)$ and NOT gate $(u,w)$ respectively, and $0\le p(y_u)\le 1+6000\eta$.
--
--   This is the gadget-assembly step of the PPAD-hardness proof of Theorem 2: the COPY gadgets give $p(x_u)=p(y_u)\pm300\eta$, and the SUM/NOT gadgets give their constraints with error $\max(300,2\Gamma)\eta$ with $\Gamma=2000$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 4.6 'Putting Pieces Together', p. 19 (with Lemmas 12–14, Λ = 40, Γ = 2000)

import Definitions.hex_92.hex_9c.Def_CorrelatedAuctionComplexity_Main_GeneralizedCircuit

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main

theorem hard_hdfpa_solution (C : GeneralizedCircuit) (hC : C.WellFormed) (hB : C.BoundedInput)
    (hn : 0 < C.n) (η : ℝ) (hη : 0 ≤ η) (q : C.HardBidder → ℝ)
    (hq : C.hardHDFPA.LegalBinary q)
    (hne : C.hardHDFPA.IsNE η (C.hardHDFPA.binaryProfile q)) :
    C.Solution (6000 * η) (fun u => q (C.outputBidder u)) := by sorry

end CorrelatedAuctionComplexity.Main
