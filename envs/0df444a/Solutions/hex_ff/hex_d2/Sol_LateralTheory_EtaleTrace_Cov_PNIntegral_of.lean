-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.PNIntegral_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:12.097368+00:00
-- url     : https://prove2.me/submissions/1d225eae-eb54-47e5-a3cd-28add3ac83eb

import Definitions.hex_01.hex_57.Def_Development_EtaleCohomology_EtaleTrace_PNBasicPf
import Definitions.hex_9c.hex_de.Def_Development_EtaleCohomology_EtaleTrace_PNIntegralPf
import Theorems.hex_a2.hex_21.Thm_LateralTheory_EtaleTrace_Cov_pn_reduced
import Theorems.hex_2a.hex_78.Thm_LateralTheory_EtaleTrace_Cov_pn_irred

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
theorem _root_.solution : PNIntegral := fun k _ d => by
  haveI := pn_reduced k d
  haveI := pn_irred k d
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end LateralTheory.EtaleTrace.Cov
