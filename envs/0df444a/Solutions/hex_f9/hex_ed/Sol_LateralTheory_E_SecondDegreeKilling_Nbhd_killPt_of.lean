-- Prove2me | solution 1 for LateralTheory.E.SecondDegreeKilling.Nbhd.killPt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:49:48.629783+00:00
-- url     : https://prove2.me/submissions/0dd54760-7e2b-441d-af14-069aaddcbb3d

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Theorems.hex_55.hex_70.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_cov_of_nbhd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp
namespace LateralTheory.E.SecondDegreeKilling.Nbhd
theorem _root_.solution (h : LeafKillNbhd) : LateralTheory.E.SecondDegreeKilling.LeafKillPt := by
  intro hH q _ k _ hq i B W Y toK ι _ p hp U m z hz
  exact cov_of_nbhd q i p ι U m z (h hH q k hq i toK ι p hp U m z hz)
end LateralTheory.E.SecondDegreeKilling.Nbhd
