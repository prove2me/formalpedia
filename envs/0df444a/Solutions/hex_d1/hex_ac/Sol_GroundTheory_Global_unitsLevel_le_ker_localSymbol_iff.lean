-- Prove2me | solution 1 for GroundTheory.Global.unitsLevel_le_ker_localSymbol_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:05.379527+00:00
-- url     : https://prove2.me/submissions/9fddac0f-074d-4b40-82fd-c889c8ee3bf8

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Theorems.hex_e3.hex_43.Thm_GroundTheory_Global_exists_unitsLevel_le_ker_localSymbol
import Theorems.hex_6f.hex_51.Thm_GroundTheory_Global_unitsLevel_antitone
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} :
    unitsLevel v n ≤ (localSymbol L v).ker ↔ localConductorExponent L v ≤ n := by
  have hne : {n : ℕ | unitsLevel v n ≤ (localSymbol L v).ker}.Nonempty :=
    exists_unitsLevel_le_ker_localSymbol L v
  exact ⟨fun h ↦ Nat.sInf_le h,
    fun h ↦ (unitsLevel_antitone v h).trans (Nat.sInf_mem hne)⟩
end GroundTheory.Global
