-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenOutChart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:45:39.046408+00:00
-- url     : https://prove2.me/submissions/1ce246e7-dd5f-4068-87e7-ee1d65abec23

import Definitions.hex_19.hex_06.Def_Development_EtaleCohomology_EtaleTrace_GenOutPf
import Definitions.hex_6c.hex_dd.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPf
import Theorems.hex_93.hex_60.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of_cut
import Theorems.hex_e2.hex_ff.Thm_LateralTheory_EtaleTrace_Cov_LocOpen_pf
import Theorems.hex_3c.hex_e3.Thm_LateralTheory_EtaleTrace_Cov_ChartMap_pf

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
theorem _root_.solution (h1 : ChartRing) (h2 : ChartGen) : GenOutChart :=
  GenOutChart_of_cut (fun X _ z => LocOpen_pf X z) (ChartMap_pf h1 h2)
end LateralTheory.EtaleTrace.Cov
