-- Prove2me | solution 2 for GroundTheory.Automorphic.Reduction.infComp_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:23:45.292687+00:00
-- url     : https://prove2.me/submissions/da7cb801-6c40-4b98-a948-30051ffa9948

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (w : InfinitePlace K) (s : 𝔸[K]) (y : Fin n → 𝔸[K]) :
    infComp w (s • y) = s.1 w • infComp w y := by 
  rfl
