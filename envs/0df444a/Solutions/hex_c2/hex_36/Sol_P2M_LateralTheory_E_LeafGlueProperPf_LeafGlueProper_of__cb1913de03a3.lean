-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafGlueProperPf_LeafGlueProper_of__cb1913de03a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:18:47.479594+00:00
-- url     : https://prove2.me/submissions/27fbccf6-c67d-4def-8bc0-eb5d113a1d8a

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Theorems.hex_e9.hex_9a.Thm_LateralTheory_E_LeafGlueProperPf_LeafGlueProper_of
import Theorems.hex_a5.hex_ee.Thm_LateralTheory_E_LeafGlueProperPf_glued_affine_curve_stalks_integrally_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution (h1 : LeafGlueExists) (h2 : LeafGlueIntegral) (h4 : LeafGlueDim)
    (h5 : LeafGlueIsProper) (h6 : LeafGlueGeneric) : LateralTheory.E.LeafNormalModelPf.LeafGlueProper :=
  LeafGlueProper_of h1 h2 glued_affine_curve_stalks_integrally_closed h4 h5 h6
end LateralTheory.E.LeafGlueProperPf
