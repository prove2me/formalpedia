-- Prove2me | solution 1 for GroundTheory.Global.hasFiniteMulSupport_localSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:50:36.889453+00:00
-- url     : https://prove2.me/submissions/fd3dac57-7c9b-4afb-8a3c-fa0f8bb027a6

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Definitions.hex_bc.hex_ad.Def_GroundTheory_GlobalFields_NormResidueSymbol_AbstractUnique
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Theorems.hex_22.hex_a7.Thm_GroundTheory_Global_eventually_units_le_ker_localSymbol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
attribute [local instance] galCommGroup
variable {K}
namespace GroundTheory.Global
theorem _root_.solution (x : IdeleGroup K) :
    Function.HasFiniteMulSupport fun v ↦ localSymbol L v (finiteProj v x) :=
  IdeleMap.hasFiniteMulSupport (G := L ≃ₐ[K] L) (fun v ↦ localSymbol L v)
    (eventually_units_le_ker_localSymbol L) x
end GroundTheory.Global
