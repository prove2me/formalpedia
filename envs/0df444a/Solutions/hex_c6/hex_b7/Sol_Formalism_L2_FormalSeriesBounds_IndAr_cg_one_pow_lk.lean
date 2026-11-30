-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.cg_one_pow_lk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:16.223928+00:00
-- url     : https://prove2.me/submissions/b5b800d4-aaf7-4660-8a9c-8238846510c4

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_e3.hex_28.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_mono
import Theorems.hex_63.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_IndAr_cg_one_pow_l
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) {e : C} (h : Cg V δ e 1) (k : ℕ) :
    Cg V (δ + k * min δ 1) (e ^ (V.l ^ k)) 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    have hk : 0 < δ + k * min δ 1 := by positivity
    have h2 := cg_one_pow_l hk ih
    rw [pow_succ, pow_mul]
    apply Cg.mono h2
    have h3 : min δ 1 ≤ min (δ + k * min δ 1) 1 := by
      apply min_le_min _ le_rfl
      have : (0 : ℝ) ≤ k * min δ 1 := by positivity
      linarith
    push_cast
    linarith
end Formalism.L2.FormalSeriesBounds.IndAr
