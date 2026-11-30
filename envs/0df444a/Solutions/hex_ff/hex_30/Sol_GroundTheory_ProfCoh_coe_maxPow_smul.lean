-- Prove2me | solution 1 for GroundTheory.ProfCoh.coe_maxPow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:24:40.03575+00:00
-- url     : https://prove2.me/submissions/cc90dc86-4620-47ed-b780-e17b205a95b4

import Mathlib
import Definitions.hex_67.hex_06.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_UnitsPower
import Definitions.hex_8a.hex_03.Def_GroundTheory_LocalFields_UnitsGalois
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_23.hex_b3.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_UnitsLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable (E F : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F]
attribute [local instance] integerAction
attribute [local instance] unitFiltrationAction maxPowAction
variable {E F}
namespace GroundTheory.ProfCoh
theorem _root_.solution (σ : F ≃ₐ[E] F) {k : ℕ} (x : maxPow F k) :
    ((σ • x : maxPow F k) : 𝒪[F]) = σ • (x : 𝒪[F]) :=
  rfl
end GroundTheory.ProfCoh
