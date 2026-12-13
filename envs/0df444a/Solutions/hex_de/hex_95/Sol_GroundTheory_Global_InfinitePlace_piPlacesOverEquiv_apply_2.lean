-- Prove2me | solution 2 for GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:52.34171+00:00
-- url     : https://prove2.me/submissions/1379adc5-fe59-41a0-94e0-39449054a0f9

import Mathlib
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_6f.hex_a9.Def_GroundTheory_GlobalFields_SemilocalAlgebras_InfiniteAdele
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
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.LiesOver TensorProduct
open GroundTheory.Global.InfinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem solution (x : (v : InfinitePlace K) → PiPlacesOver (L := L) v)
    (w : InfinitePlace L) :
    piPlacesOverEquiv x w = x (w.comap (algebraMap K L)) ⟨w, liesOver_comap w⟩ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold piPlacesOverEquiv; try unfold w.comap; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
