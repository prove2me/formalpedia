-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.plc_plEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:20:18.787327+00:00
-- url     : https://prove2.me/submissions/79f7d5f0-93fe-407c-8fb5-58b6953a6449

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Theorems.hex_61.hex_5f.Thm_Formalism_L2_G_ServJoint_vw_resChar
import Theorems.hex_3d.hex_ed.Thm_Formalism_L2_DIV_vw_prime_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
namespace Formalism.L2.G.ServJoint
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) : Formalism.EigenvalueLevelCeiling.plc (D.plEq w) = D.what₂.places.resChar w := by
  by_contra hne
  have h0 := Formalism.L2.DIV.vw_prime_eq_zero (D.plEq w) (D.what₂.places.resChar_prime w) (fun h => hne h.symm)
  rw [vw_resChar] at h0
  have := D.what₂.places.ramIdx_pos w
  omega
end Formalism.L2.G.ServJoint
