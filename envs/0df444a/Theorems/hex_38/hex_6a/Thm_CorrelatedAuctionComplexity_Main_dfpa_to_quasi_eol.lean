-- Prove2me | Theorems.hex_38.hex_6a.Thm_CorrelatedAuctionComplexity_Main_dfpa_to_quasi_eol
-- name    : CorrelatedAuctionComplexity.Main.dfpa_to_quasi_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:05.994321+00:00
-- url     : https://prove2.me/theorems/386aea7a-f72e-587c-b737-06094adf9225
-- title:
--   Approximate MBNE of a DFPA reduces to End-of-Line
-- statement:
--   For every fixed rational $\varepsilon>0$, the problem of computing an $\varepsilon$-approximate mixed Bayes–Nash equilibrium of a discrete first-price auction with correlated prior (bids and values in $[0,1]$, the prior listed explicitly) reduces in polynomial time to End-of-Line:
--   $$\mathrm{DFPA}_{\varepsilon}\le_p \mathrm{EOL}' .$$
--   Answers must be rational profiles whose binary record has length at most the mission's polynomial witness bound.
--
--   The reduction follows the source's membership argument: approximate fixed points of Nash's map for the game of type clones (the hypergraph decomposition of Definition 18) are approximate equilibria (Etessami–Yannakakis), and approximate fixed points of a polynomially computable, polynomially continuous map are found by Sperner path following, which is an End-of-Line instance.
--
--   **Formalization Note** $\mathrm{EOL}'$ is the platform End-of-Line problem of Hansen and Nie (ConstrSOSP circuits).
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 5.2 (Lemmas 19, 20) and Section 4.7 (Lemmas 15, 16; Nash's map and Etessami–Yannakakis Propositions 2.2–2.3)

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.dfpa_to_quasi_eol (ε : ℚ) (hε : 0 < ε) :
    CardinalMatching.SearchReduces (CorrelatedAuctionComplexity.Main.dAuctionSearch ε)
      QuasiStrictNE.EndOfLine := by sorry
