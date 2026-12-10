-- Prove2me | solution 1 for GlobalTheory.PolFan.isPolFan_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:41.331657+00:00
-- url     : https://prove2.me/submissions/a93b863b-7eaf-4973-b4d9-d112eb07e333

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Theorems.hex_c5.hex_37.Thm_GlobalTheory_PolFan_isPolFanOn_of_subsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X]
  {X₁ : Type} [AddCommGroup X₁] [Module O X₁] [Module.Finite O X₁] {m : ℕ}
variable {bar φ X}
namespace GlobalTheory.PolFan
theorem _root_.solution [IsDomain O] : IsPolFan bar 0 φ := fun X _ _ _ _ hX =>
  haveI : Subsingleton X := Module.finrank_zero_iff.1 (Nat.le_zero.1 hX)
  isPolFanOn_of_subsingleton
end GlobalTheory.PolFan
