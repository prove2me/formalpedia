-- Prove2me | Theorems.hex_34.hex_7f.Thm_PvsNP_SaturatedSketchPeriods_saturated_exact_sketch_image_bound
-- name    : PvsNP.SaturatedSketchPeriods.saturated_exact_sketch_image_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:58:22.470398+00:00
-- url     : https://prove2.me/theorems/347f42c3-bc74-4ce0-bf51-83e2f58072cb
-- title:
--   Coordinate pinning with unique accepted extensions forces nearly injective exact sketches
-- statement:
--   Consider binary tables indexed by Boolean assignments to a finite set of address coordinates. The acceptance set is closed under pinning any address coordinate to false and repeating the cofactor. For each coordinate some accepted repeated cofactor has a unique accepted extension. An exact sketch whose collisions are preserved by addition of arbitrary binary tables has at least half as many output values as there are input tables.
-- source:
--   Additive periods forced by saturated cofactors in exact circuit minimization.

import Mathlib

set_option autoImplicit false

theorem PvsNP.SaturatedSketchPeriods.saturated_exact_sketch_image_bound {I Summary : Type}
    [Fintype I] [DecidableEq I] [DecidableEq Summary]
    (accepted : Set ((I → Bool) → ZMod 2))
    (closed : ∀ i f, f ∈ accepted → (fun x => f (Function.update x i false)) ∈ accepted)
    (saturated : ∀ i, ∃ hard ∈ accepted,
      (∀ x, hard (Function.update x i false) = hard x) ∧
      ∀ f ∈ accepted, (∀ x, f (Function.update x i false) = hard x) → f = hard)
    (sketch : ((I → Bool) → ZMod 2) → Summary)
    (determines : ∀ x y, sketch x = sketch y → (x ∈ accepted ↔ y ∈ accepted))
    (translate : ∀ x y, sketch x = sketch y → ∀ z, sketch (x + z) = sketch (y + z)) :
    2 ^ Fintype.card (I → Bool) ≤ 2 * (Finset.univ.image sketch).card := by sorry
