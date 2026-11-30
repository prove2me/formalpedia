-- Prove2me | solution 1 for GlobalTheory.PlaceProj.ev_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:19:21.998055+00:00
-- url     : https://prove2.me/submissions/1bb9afe7-cc73-4f74-b84d-6b1316e94cc1

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : O →+* Matrix n n C} {a : ℕ → O} {M : Matrix n n C}
namespace GlobalTheory.PlaceProj
theorem _root_.solution (N : ℕ) (w : ℝ) : ∀ᶠ m : ℕ in Filter.atTop, (N : ℝ) ≤ m + w := by
  obtain ⟨m0, h⟩ := exists_nat_ge (N - w)
  filter_upwards [Filter.eventually_ge_atTop m0] with m hm
  have : (m0 : ℝ) ≤ m := by exact_mod_cast hm
  linarith
end GlobalTheory.PlaceProj
