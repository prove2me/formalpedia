-- Prove2me | Theorems.hex_32.hex_6f.Thm_VHC_kemenyPrime_ccav_sigma2
-- name    : VHC.kemenyPrime_ccav_sigma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:14:19.086794+00:00
-- url     : https://prove2.me/theorems/326f7c6f-c7f2-54b0-8088-58e8ae04ffab
-- title:
--   Kemeny$'$-CCAV is in $\Sigma_2^p$
-- statement:
--   The language of codes of yes-instances of Kemeny$'$-CCAV (votes may omit candidates) is in $\Sigma_2^p$ (`BudgetCoreExchange.Sigma2P`, Cook's model). Guess the added voters and a ranking with $p$ on top, then check in polynomial time that no ranking has a smaller Kemeny score.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Section 3 (Theorem 7) and Appendix (Feedback-Arc-Set-Member-Add-Arcs, proof of Theorem 7); Hemaspaandra–Spakowski–Vogel 2005, Lemma 4.8

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC

/-- Kemeny′-CCAV is in Σᵖ₂. -/
theorem kemenyPrime_ccav_sigma2 :
    langOf (CCAV false KemenyWinner) ∈ BudgetCoreExchange.Sigma2P Sym := by
  sorry

end VHC
