-- Prove2me | solution 2 for GroundTheory.LocalField.FormalGroup.ltPolyIter_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:19:33.440324+00:00
-- url     : https://prove2.me/submissions/60bd5c7d-7180-46a1-b138-f1dbe8e4d11c

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem solution (π : 𝒪[K]) (n : ℕ) :
    ltPolyIter π (n + 1) = (ltPoly π).comp (ltPolyIter π n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
