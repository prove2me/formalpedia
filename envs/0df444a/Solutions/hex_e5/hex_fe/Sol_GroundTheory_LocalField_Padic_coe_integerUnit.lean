-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.coe_integerUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:38:20.563691+00:00
-- url     : https://prove2.me/submissions/42316af7-6e1f-47b8-8ebb-7be4e03e5723

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution (u : ℤ_[p]ˣ) :
    (((integerUnit p u : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) :=
  rfl
end GroundTheory.LocalField.Padic
