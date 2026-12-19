-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_FibreProduct_full_392e6dfc036b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:55:14.353085+00:00
-- url     : https://prove2.me/submissions/16211f30-2c07-4387-8c2e-5796946a2e27

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_34.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagDiv_full_5630590106e0
import Theorems.hex_6d.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagPull_full_202b9c56bd47
import Theorems.hex_97.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Inter_WWArithVar_full_0736bd72ed1e
import Theorems.hex_47.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreProduct_proof_e775bbb8adf4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Inter
namespace FibreProduct
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.FibreProduct.Statement :=
  GroundTheory.Heights₂.Heights.Inter.FibreProduct.proof GroundTheory.Heights₂.Heights.Inter.WWArithVar.full GroundTheory.Heights₂.Heights.Inter.DiagDiv.full GroundTheory.Heights₂.Heights.Inter.DiagPull.full
end FibreProduct
end GroundTheory.Heights₂.Heights.Inter
