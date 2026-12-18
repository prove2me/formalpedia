-- Prove2me | solution 1 for GlobalTheory.T.cubical_function_lift_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:00.272254+00:00
-- url     : https://prove2.me/submissions/a9573b84-a036-435c-93c1-11c6999f5372

import Mathlib
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionLiftUnits
import Mathlib
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionLiftUnitsStatement
import Theorems.hex_29.hex_b8.Thm_GlobalTheory_exists_even_cube_correction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (U V : Type) [CommGroup U] [CommGroup V] (e : U →* V), Function.Injective e → ∀ a : X → V, (∀ x y w : X, ∃ u : U, a (x + y + w) * a x * a y * a w = e u * (a (x + y) * a (x + w) * a (y + w))) → (∀ x : X, ∃ u : U, a (-x) = e u * a x) → ∃ c : X → V, (∀ x y w : X, c (x + y + w) * c x * c y * c w = c (x + y) * c (x + w) * c (y + w)) ∧ (∀ x : X, c (-x) = c x) ∧ ∀ x : X, ∃ u : U, c x * a x = e u := by
  first | exact @GlobalTheory.exists_even_cube_correction | exact GlobalTheory.exists_even_cube_correction | (intros; apply GlobalTheory.exists_even_cube_correction <;> assumption)
end _root_.GlobalTheory.T
