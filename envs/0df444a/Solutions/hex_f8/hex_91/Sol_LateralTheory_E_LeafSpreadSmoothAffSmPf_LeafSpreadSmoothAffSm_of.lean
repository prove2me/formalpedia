-- Prove2me | solution 1 for LateralTheory.E.LeafSpreadSmoothAffSmPf.LeafSpreadSmoothAffSm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:14:39.169569+00:00
-- url     : https://prove2.me/submissions/1917d6ba-9874-4888-9c4c-cdc77eb8eefb

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
import Theorems.hex_78.hex_b4.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafSmoothOfLocus
import Theorems.hex_10.hex_57.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafClosedConstructible
import Theorems.hex_30.hex_cd.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafGenericNbhd
import Theorems.hex_dc.hex_3c.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafAvoidConstructible_of
import Theorems.hex_66.hex_c0.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafSpreadOpen_of
import Theorems.hex_ec.hex_24.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_LeafSpreadSmoothAffSm_of_cut
import Theorems.hex_d4.hex_c9.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafGenericSmooth_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothAffSmPf
namespace LateralTheory.E.LeafSpreadSmoothAffSmPf
theorem _root_.solution (hD : LeafStalkDescend) :
    LeafSpreadSmoothAffSm :=
  LeafSpreadSmoothAffSm_of_cut (leafGenericSmooth_of hD) (leafSpreadOpen_of leafClosedConstructible (leafAvoidConstructible_of leafGenericNbhd))
    leafSmoothOfLocus
end LateralTheory.E.LeafSpreadSmoothAffSmPf
