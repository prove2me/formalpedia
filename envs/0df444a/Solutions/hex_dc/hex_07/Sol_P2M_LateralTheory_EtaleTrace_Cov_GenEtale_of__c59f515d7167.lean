-- Prove2me | solution 1 for P2M_LateralTheory_EtaleTrace_Cov_GenEtale_of__c59f515d7167
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:36.42453+00:00
-- url     : https://prove2.me/submissions/c2326b21-054e-4d46-bb09-37a7ef42d661

import Definitions.hex_cc.hex_b4.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePfBasic
import Definitions.hex_ca.hex_85.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePfCut
import Theorems.hex_3b.hex_9a.Thm_LateralTheory_EtaleTrace_Cov_GenAffineSetup_of
import Theorems.hex_5c.hex_fa.Thm_LateralTheory_EtaleTrace_Cov_GenEtale_of
import Theorems.hex_86.hex_99.Thm_LateralTheory_EtaleTrace_Cov_etaleOverBasic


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
theorem _root_.solution (h1 : GenAffineData) (h2 : GenEtaleAtBot) : GenEtale :=
  GenEtale_of (GenAffineSetup_of h1 h2) etaleOverBasic
end LateralTheory.EtaleTrace.Cov
