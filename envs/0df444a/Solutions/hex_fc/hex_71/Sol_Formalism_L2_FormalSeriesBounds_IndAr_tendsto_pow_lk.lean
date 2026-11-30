-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.tendsto_pow_lk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:10.272245+00:00
-- url     : https://prove2.me/submissions/187c5857-a567-4514-9261-286e6f80928f

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_cd.hex_66.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_pow_mul
import Theorems.hex_c6.hex_b7.Thm_Formalism_L2_FormalSeriesBounds_IndAr_cg_one_pow_lk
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
private theorem ge_mono_lemma_3 {w w' : ℝ} {a : C} (ha : V.Ge w a) (h : w' ≤ w) : V.Ge w' a :=
  le_trans (WithTop.coe_le_coe.2 h) ha
private theorem ge_neg_lemma_4 {w : ℝ} {a : C} (ha : V.Ge w a) : V.Ge w (-a) := by
  unfold VF.Ge at *
  rwa [AddValuation.map_neg]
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
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) {e ε : C} (_he : V.Ge 0 e) (hε : ε = 0 ∨ ε = 1) (h : Cg V δ e ε) :
    ∀ K : ℝ, ∃ k0 : ℕ, ∀ k ≥ k0, V.Ge K (ε - e ^ (V.l ^ k)) := by
  have hlt : ∀ k : ℕ, k < V.l ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have := V.l_prime.two_le
      nlinarith
  intro K
  rcases hε with rfl | rfl
  · have he : V.Ge δ e := by
      have h' := h
      unfold Cg at h'
      rwa [sub_zero] at h'
    obtain ⟨k0, hk0⟩ := exists_nat_gt (K / δ)
    refine ⟨k0, fun k hk => ?_⟩
    rw [zero_sub]
    apply ge_neg_lemma_4
    apply ge_mono_lemma_3 (ge_pow_mul he (V.l ^ k))
    have h1 : (k : ℝ) < ((V.l ^ k : ℕ) : ℝ) := by exact_mod_cast hlt k
    have h2 : K / δ < ((V.l ^ k : ℕ) : ℝ) := by
      calc K / δ < k0 := hk0
        _ ≤ k := by exact_mod_cast hk
        _ < _ := h1
    rw [div_lt_iff₀ hδ] at h2
    linarith
  · have h1 := cg_one_pow_lk hδ h
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    obtain ⟨k0, hk0⟩ := exists_nat_gt (K / min δ 1)
    refine ⟨k0, fun k hk => ?_⟩
    apply ge_mono_lemma_3 (Cg.symm (h1 k))
    have h2 : K / min δ 1 < k := lt_of_lt_of_le hk0 (by exact_mod_cast hk)
    rw [div_lt_iff₀ hm] at h2
    linarith
end Formalism.L2.FormalSeriesBounds.IndAr
