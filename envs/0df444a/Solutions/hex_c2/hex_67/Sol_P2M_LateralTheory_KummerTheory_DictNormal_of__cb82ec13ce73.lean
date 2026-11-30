-- Prove2me | solution 1 for P2M_LateralTheory_KummerTheory_DictNormal_of__cb82ec13ce73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:10.873193+00:00
-- url     : https://prove2.me/submissions/c553c379-97e6-47df-b480-9fa5ce5f0b3d

import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
import Theorems.hex_d8.hex_f0.Thm_LateralTheory_KummerTheory_DictNormal_of
import Theorems.hex_a8.hex_62.Thm_LateralTheory_KummerTheory_nrmDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (hM : NrmMk) : DictNormal := DictNormal_of hM nrmDelta
end LateralTheory.KummerTheory
