-- Prove2me | solution 1 for GroundTheory.Global.localConductorExponent_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:11.22622+00:00
-- url     : https://prove2.me/submissions/1893f07c-12cd-4e25-909b-5ab7b0479627

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Theorems.hex_d1.hex_ac.Thm_GroundTheory_Global_unitsLevel_le_ker_localSymbol_iff
import Theorems.hex_38.hex_d3.Thm_GroundTheory_Global_unitFiltrationUnits_zero_eq_unitsLevel_zero
import Theorems.hex_52.hex_56.Thm_GroundTheory_Global_ramificationIdx_eq_one_of_units_le_ker_localSymbol
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
import Theorems.hex_04.hex_1f.Thm_GroundTheory_Global_units_le_ker_localSymbol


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
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    localConductorExponent L v = 0 ↔ w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [← Nat.le_zero, ← unitsLevel_le_ker_localSymbol_iff]
  constructor
  · intro h
    exact ramificationIdx_eq_one_of_units_le_ker_localSymbol v
      (by rw [unitFiltrationUnits_zero_eq_unitsLevel_zero]; exact h) w
  · intro he
    rw [unitsLevel_zero]
    exact units_le_ker_localSymbol L v ⟨w, inferInstance⟩ he
end GroundTheory.Global
