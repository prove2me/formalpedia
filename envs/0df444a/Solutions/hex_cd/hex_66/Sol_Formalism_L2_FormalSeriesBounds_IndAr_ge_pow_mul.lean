-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.ge_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:05:12.504581+00:00
-- url     : https://prove2.me/submissions/36cd92d9-10d1-4715-9388-ada996d727fa

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero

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
private theorem ge_mul_lemma_2 {w w' : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w' b) : V.Ge (w + w') (a * b) := by
  unfold VF.Ge at *
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add ha hb
private theorem ge_mono_lemma_3 {w w' : ℝ} {a : C} (ha : V.Ge w a) (h : w' ≤ w) : V.Ge w' a :=
  le_trans (WithTop.coe_le_coe.2 h) ha
private theorem ge_one_lemma_5 : V.Ge 0 (1 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_one]
  simp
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
theorem _root_.solution {δ : ℝ} {e : C} (h : V.Ge δ e) (n : ℕ) : V.Ge (n * δ) (e ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact ge_one_lemma_5
  | succ n ih =>
    rw [pow_succ]
    apply ge_mono_lemma_3 (ge_mul_lemma_2 ih h)
    push_cast
    linarith
end Formalism.L2.FormalSeriesBounds.IndAr
