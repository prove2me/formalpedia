-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_isComplete_6753c92384f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:14:32.454017+00:00
-- url     : https://prove2.me/submissions/5d532e0b-771c-4e3f-a988-148fa8bad45e

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_63.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976
import Theorems.hex_2a.hex_db.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ball_closed_e192ab931b7e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
include hπ h0 h1 hD
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution [CompleteSpace C] (hc : IsClosed (M : Set C)) :
    IsAdicComplete (maximalIdeal (ball M)) (ball M) := by
  have := (ball_closed hc).completeSpace_coe
  exact (isAdic hπ h0 h1 hD).isAdicComplete_iff.mpr ⟨this, inferInstance⟩
end Formalism.BasicNotions.Examples₂.Ur
