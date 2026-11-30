-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.Cg.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:16:51.903861+00:00
-- url     : https://prove2.me/submissions/de9d40bc-0ce0-4071-ac69-d89857c37c81

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cc.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_ge_mul_of_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_add_lemma {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w b) : V.Ge w (a + b) :=
  le_trans (le_min ha hb) (V.v.map_add a b)
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
namespace Cg
theorem _root_.solution {δ : ℝ} {x x' y y' : C} (hx : V.Ge 0 x) (hy' : V.Ge 0 y') (h1 : Cg V δ x x') (h2 : Cg V δ y y') :
    Cg V δ (x * y) (x' * y') := by
  unfold Cg at *
  have e : x * y - x' * y' = (y - y') * x + (x - x') * y' := by ring
  rw [e]
  exact ge_add_lemma (valuation_ge_mul_of_nonneg h2 hx) (valuation_ge_mul_of_nonneg h1 hy')
end Cg
end Formalism.L2.FormalSeriesBounds.IndAr
