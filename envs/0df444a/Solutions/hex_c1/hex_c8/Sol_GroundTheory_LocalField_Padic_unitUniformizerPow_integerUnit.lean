-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.unitUniformizerPow_integerUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:14:51.605354+00:00
-- url     : https://prove2.me/submissions/f6fac55b-54ed-4c5e-8d22-14f48f5c769f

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
theorem _root_.solution (x : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (r : ℤ)
    (hx : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ r) :
    unitUniformizerPow (irreducible_natCast_integer p) (integerUnit p u) r = x := by
  apply Units.ext
  rw [hx, unitUniformizerPow, Units.val_mul, Units.coe_map, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  rfl
end GroundTheory.LocalField.Padic
