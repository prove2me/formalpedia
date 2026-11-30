-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenOutChart_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:10:11.715227+00:00
-- url     : https://prove2.me/submissions/e4649118-f9db-4293-9b90-cffa9158386c

import Definitions.hex_e8.hex_8c.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfSect
import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Theorems.hex_90.hex_4a.Thm_LateralTheory_EtaleTrace_Cov_ChartGen_of
import Theorems.hex_87.hex_c1.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of_gen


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
theorem _root_.solution (h1 : ChartOverK) (h2 : ChartGenOn) : GenOutChart :=
  GenOutChart_of_gen (ChartGen_of h1 h2)
end LateralTheory.EtaleTrace.Cov
