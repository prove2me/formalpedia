-- Prove2me | solution 2 for GroundTheory.Global.smul_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:18.366854+00:00
-- url     : https://prove2.me/submissions/7e59fecb-4a15-41ae-aba2-1bc6313bb57f

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
omit [NumberField K]
theorem solution (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    σ • IdeleClassGroup.mk L x = IdeleClassGroup.mk L (σ • x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
