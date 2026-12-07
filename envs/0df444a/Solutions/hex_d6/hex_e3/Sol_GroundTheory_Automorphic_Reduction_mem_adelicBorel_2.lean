-- Prove2me | solution 2 for GroundTheory.Automorphic.Reduction.mem_adelicBorel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:13.299701+00:00
-- url     : https://prove2.me/submissions/3f3db6d0-b3c6-4d3c-910a-ee61285bbe8a

import Mathlib
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_5f.hex_29.Def_GroundTheory_GlobalFields_IdeleGroups_UnitBound
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] {n : ℕ}
variable [NumberField K]
theorem solution {b : AdelicGLn.AdelicGL K n} :
    b ∈ adelicBorel ↔ (b : Matrix (Fin n) (Fin n) 𝔸[K]).IsUpperTriangular := by 
  exact Iff.rfl
