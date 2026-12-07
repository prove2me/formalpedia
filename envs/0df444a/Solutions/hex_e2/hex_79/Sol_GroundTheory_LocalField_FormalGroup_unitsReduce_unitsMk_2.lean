-- Prove2me | solution 2 for GroundTheory.LocalField.FormalGroup.unitsReduce_unitsMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:19.648364+00:00
-- url     : https://prove2.me/submissions/f3480232-0ec6-4274-8cf5-a95afa90aa3f

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K]
theorem solution (π : 𝒪[K]) {m n : ℕ} (h : m ≤ n) (u : 𝒪[K]ˣ) :
    unitsReduce π h (unitsMk π n u) = unitsMk π m u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
