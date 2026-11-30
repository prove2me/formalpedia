-- Prove2me | solution 1 for Scott1982.InfoSys.exists_isLUB_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:48.411204+00:00
-- url     : https://prove2.me/submissions/e81bc080-2f06-4385-ad15-b64b0ac90f69

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Theorems.hex_37.hex_e0.Thm_Scott1982_InfoSys_le_familySup
import Theorems.hex_f8.hex_13.Thm_Scott1982_InfoSys_familySup_le
import Theorems.hex_0c.hex_4f.Thm_Scott1982_InfoSys_finitelyConsistent_of_upperBound

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (S : Set sys.Element) :
    (∃ z : sys.Element, (∀ x ∈ S, x ≤ z) ∧ ∀ w, (∀ x ∈ S, x ≤ w) → z ≤ w) ↔
      Nonempty (sys.IsFinitelyConsistent (sys.familyUnionCarrier S)) := by
  constructor
  · rintro ⟨z, hub, _⟩
    exact ⟨sys.finitelyConsistent_of_upperBound S hub⟩
  · rintro ⟨hU⟩
    refine ⟨sys.familySup S hU, fun x hx => sys.le_familySup S hU hx,
      fun w hw => sys.familySup_le S hU hw⟩
end Scott1982.InfoSys
