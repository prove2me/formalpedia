-- Prove2me | solution 2 for GroundTheory.GroupCoh.whiskerRight_cupCochain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:26:25.498861+00:00
-- url     : https://prove2.me/submissions/022740b1-68b1-4a6f-8c0f-97676e3eb26d

import Mathlib
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_34.hex_90.Def_GroundTheory_TateCohomology_CupConnecting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
universe u
open CategoryTheory MonoidalCategory TensorProduct groupCohomology Limits
open GroundTheory GroundTheory.GroupCoh
variable {k G : Type u} [CommRing k] [Group G]
variable {A A' B B' : Rep k G} {p q n : ℕ}
theorem solution (φ : A ⟶ A') (h : p + q = n) (f : (Fin p → G) → A)
    (g : (Fin q → G) → B) (x : Fin n → G) :
    (φ ▷ B).hom (cupCochain h f g x) = cupCochain h (fun v => φ.hom (f v)) g x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
