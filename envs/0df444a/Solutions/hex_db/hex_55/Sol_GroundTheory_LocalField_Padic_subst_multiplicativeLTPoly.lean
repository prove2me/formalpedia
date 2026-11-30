-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.subst_multiplicativeLTPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:20:11.259687+00:00
-- url     : https://prove2.me/submissions/637c3fac-55d4-4be5-965f-3ceda27fae2e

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
variable (p : ℕ) [hp : Fact p.Prime]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution {τ : Type*} {a : MvPowerSeries τ 𝒪[ℚ_[p]]}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    PowerSeries.subst a (multiplicativeLTPoly p : PowerSeries 𝒪[ℚ_[p]]) = (1 + a) ^ p - 1 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [multiplicativeLTPoly, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X, ← PowerSeries.coe_substAlgHom hs, map_sub, map_pow,
    map_add, map_one, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs]
end GroundTheory.LocalField.Padic
