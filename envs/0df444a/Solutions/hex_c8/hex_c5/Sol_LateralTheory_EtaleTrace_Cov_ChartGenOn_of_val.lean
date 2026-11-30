-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.ChartGenOn_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:44.713743+00:00
-- url     : https://prove2.me/submissions/4eede6bb-b4cb-4465-ac3d-b2bf5545da26

import Definitions.hex_20.hex_a8.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPfCut
import Definitions.hex_de.hex_0d.Def_Development_EtaleCohomology_EtaleTrace_ChartGenOnPf
import Theorems.hex_fc.hex_c0.Thm_LateralTheory_EtaleTrace_Cov_ChartGenMem_pf
import Theorems.hex_bf.hex_8b.Thm_LateralTheory_EtaleTrace_Cov_ChartGenOn_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h : ChartGenVal) : ChartGenOn := ChartGenOn_of ChartGenMem_pf h
end LateralTheory.EtaleTrace.Cov
