-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenEtale_of_atBot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:38.106825+00:00
-- url     : https://prove2.me/submissions/f2922dd6-8f38-48b0-9291-5d2107abd643

import Definitions.hex_ca.hex_85.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePfCut
import Definitions.hex_37.hex_5e.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePfData
import Theorems.hex_bd.hex_c0.Thm_LateralTheory_EtaleTrace_Cov_genAffineData
import Theorems.hex_dc.hex_07.Thm_P2M_LateralTheory_EtaleTrace_Cov_GenEtale_of__c59f515d7167


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h : GenEtaleAtBot) : GenEtale := GenEtale_of' genAffineData h
end LateralTheory.EtaleTrace.Cov
