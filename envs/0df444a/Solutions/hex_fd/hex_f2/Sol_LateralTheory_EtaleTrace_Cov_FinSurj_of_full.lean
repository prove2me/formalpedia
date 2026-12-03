-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.FinSurj_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:04:17.365216+00:00
-- url     : https://prove2.me/submissions/33d7029c-6699-4eee-9916-6cedf6fb0ca6

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
import Theorems.hex_bc.hex_36.Thm_LateralTheory_EtaleTrace_Cov_FSAffine_pf
import Theorems.hex_87.hex_da.Thm_LateralTheory_EtaleTrace_Cov_FSDense_pf
import Theorems.hex_03.hex_28.Thm_LateralTheory_EtaleTrace_Cov_FinSurj_of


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
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h1 : PNBasic) : FinSurj := FinSurj_of h1 FSAffine_pf FSDense_pf
end LateralTheory.EtaleTrace.Cov
