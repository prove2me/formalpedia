-- Prove2me | solution 1 for LateralTheory.E.E4.CurveCut.CoverPf.LeafCover_of_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:51.70554+00:00
-- url     : https://prove2.me/submissions/7fb9c5ae-0f2e-47b0-bf63-683d5fe2793f

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Theorems.hex_86.hex_ff.Thm_LateralTheory_E_E4_CurveCut_CoverPf_LeafAffCover_of
import Theorems.hex_a8.hex_bc.Thm_LateralTheory_E_E4_CurveCut_CoverPf_LeafDedRing_of
import Theorems.hex_44.hex_a3.Thm_P2M_LateralTheory_E_E4_CurveCut_CoverPf_LeafCover_of__81839f59f916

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
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4
namespace LateralTheory.E.E4.CurveCut.CoverPf
theorem _root_.solution (h2 : LeafTwoPts) (hA : LeafComplAffine) (hd : LeafDim1) (hn : LeafNormal) : LeafCover :=
  LeafCover_of' (LeafAffCover_of h2 hA) (LeafDedRing_of hd hn)
end LateralTheory.E.E4.CurveCut.CoverPf
