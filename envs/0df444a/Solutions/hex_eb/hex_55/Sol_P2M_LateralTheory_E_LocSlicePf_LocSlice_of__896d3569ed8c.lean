-- Prove2me | solution 1 for P2M_LateralTheory_E_LocSlicePf_LocSlice_of__896d3569ed8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:27.567044+00:00
-- url     : https://prove2.me/submissions/16cbff97-7e3e-4d3c-a5ba-5f983a213264

import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
import Theorems.hex_41.hex_a6.Thm_LateralTheory_E_LocSlicePf_InjOver_of
import Theorems.hex_7e.hex_b5.Thm_LateralTheory_E_LocSlicePf_LocSlice_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf
namespace LateralTheory.E.LocSlicePf
theorem _root_.solution (hM : PullMono) : LateralTheory.E.LeafLocPf.LocSlice := LocSlice_of (InjOver_of hM)
end LateralTheory.E.LocSlicePf
