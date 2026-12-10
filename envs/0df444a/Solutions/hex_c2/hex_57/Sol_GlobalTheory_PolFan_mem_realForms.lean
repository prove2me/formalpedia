-- Prove2me | solution 1 for GlobalTheory.PolFan.mem_realForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T10:18:42.86641+00:00
-- url     : https://prove2.me/submissions/45f0aad6-e78f-4cb2-b40d-47edd2efc74d

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal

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
variable {O : Type} [CommRing O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X]
  {X₁ : Type} [AddCommGroup X₁] [Module O X₁]
variable {bar X}
namespace GlobalTheory.PolFan
theorem _root_.solution {B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} : B ∈ realForms bar X ↔
    (∀ y z, B y z = B z y) ∧ ∀ (a : O) y z, B (a • y) z = B y (bar a • z) := Iff.rfl
end GlobalTheory.PolFan
