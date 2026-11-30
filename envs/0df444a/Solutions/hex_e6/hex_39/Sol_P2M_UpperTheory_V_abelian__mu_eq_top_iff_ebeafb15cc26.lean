-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__mu_eq_top_iff_ebeafb15cc26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:14:54.395381+00:00
-- url     : https://prove2.me/submissions/95f74ef2-38ae-41ab-b63e-b91117ed7740

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.abelian₂.pt_ofPt
attribute [local simp] UpperTheory.V.abelian₂.ev_X
attribute [local simp] UpperTheory.V.abelian₂.ev_C

set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.abelian₂
theorem _root_.solution {f : O⟦X⟧} : mu f = ⊤ ↔ f = 0 := by
  unfold mu
  rw [iInf_eq_top, PowerSeries.ext_iff]
  simp [IsDiscreteValuationRing.addVal_eq_top_iff]
end UpperTheory.V.abelian₂
