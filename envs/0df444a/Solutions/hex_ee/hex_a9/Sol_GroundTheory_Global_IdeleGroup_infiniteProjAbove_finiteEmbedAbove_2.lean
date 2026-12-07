-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.infiniteProjAbove_finiteEmbedAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:34.762486+00:00
-- url     : https://prove2.me/submissions/b83500d5-d921-438f-9ee8-ccd56f68ea48

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
theorem solution (v' : HeightOneSpectrum (𝓞 K))
    (y : (w : PlacesOver L v') → (w.1.adicCompletion L)ˣ) :
    infiniteProjAbove v (finiteEmbedAbove v' y) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
