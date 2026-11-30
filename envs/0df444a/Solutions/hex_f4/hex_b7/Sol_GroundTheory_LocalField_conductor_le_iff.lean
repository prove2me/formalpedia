-- Prove2me | solution 1 for GroundTheory.LocalField.conductor_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:34:52.671663+00:00
-- url     : https://prove2.me/submissions/d7980482-69ee-48b2-874f-1bc35469bdbd

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_a6.hex_41.Thm_GroundTheory_LocalField_exists_unitFiltrationUnits_le
import Theorems.hex_44.hex_91.Thm_GroundTheory_LocalField_isOpen_range_normUnits_and_finiteIndex
import Theorems.hex_bd.hex_6a.Thm_GroundTheory_LocalField_unitFiltrationUnits_antitone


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
open ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L]
namespace GroundTheory.LocalField
theorem _root_.solution [IsSepClosure K Ω] (n : ℕ) :
    conductor L ≤ n ↔ unitFiltrationUnits K n ≤ (normUnits K L).range := by
  have hne : {n : ℕ | unitFiltrationUnits K n ≤ (normUnits K L).range}.Nonempty :=
    exists_unitFiltrationUnits_le (isOpen_range_normUnits_and_finiteIndex L).1
  constructor
  · intro h
    exact (unitFiltrationUnits_antitone h).trans (Nat.sInf_mem hne)
  · intro h
    exact Nat.sInf_le h
end GroundTheory.LocalField
