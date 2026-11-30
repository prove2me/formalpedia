-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.infiniteProjAbove_infiniteEmbedAbove_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:34:08.156394+00:00
-- url     : https://prove2.me/submissions/53427a0b-95bc-4c6b-b614-b2c606fc11dd

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Theorems.hex_76.hex_e5.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedAbove_fst_of_not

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
omit [NumberField K]
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution {v v' : InfinitePlace K} (h : v' ≠ v)
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    infiniteProjAbove v' (infiniteEmbedAbove v y) = 1 := by
  funext u
  refine Units.ext ?_
  rw [coe_infiniteProjAbove_apply, coe_infiniteEmbedAbove_fst_of_not v y]
  · rfl
  · intro hu
    apply h
    rw [← (InfinitePlace.liesOver_iff_comap_eq v' u.1).1 u.2,
      (InfinitePlace.liesOver_iff_comap_eq v u.1).1 hu]
end GroundTheory.Global.IdeleGroup
