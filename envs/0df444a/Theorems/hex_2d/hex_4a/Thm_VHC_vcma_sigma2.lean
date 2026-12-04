-- Prove2me | Theorems.hex_2d.hex_4a.Thm_VHC_vcma_sigma2
-- name    : VHC.vcma_sigma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:27:27.85895+00:00
-- url     : https://prove2.me/theorems/2d4ac226-6396-54a7-9363-5d322824c0d9
-- title:
--   Vertex-Cover-Member-Add is in $\Sigma_2^p$
-- statement:
--   The language of codes of yes-instances of Vertex-Cover-Member-Add is in $\Sigma_2^p$ (in the $\exists\forall$ form `BudgetCoreExchange.Sigma2P`, Cook's machine model): guess the added set $W$ and a vertex cover $X$ containing $\hat v$, then check in polynomial time that every vertex cover $Y$ of the resulting graph has $|X| \le |Y|$.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Section 3, Theorem 3 (Vertex-Cover-Member-Add is Σ2p-complete) and its proof

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC

/-- Vertex-Cover-Member-Add is in Σᵖ₂. -/
theorem vcma_sigma2 : langOf VCMemberAdd ∈ BudgetCoreExchange.Sigma2P Sym := by sorry

end VHC
