-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.structEqAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:54.655591+00:00
-- url     : https://prove2.me/submissions/2ec88525-305e-4136-a757-b7936761a454

import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_c5.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_ScaledSecondIntegral
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Theorems.hex_26.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_Cart_expansionL
import Theorems.hex_e3.hex_33.Thm_Formalism_L2_FormalSeriesBounds_Sys_mem
import Theorems.hex_2c.hex_6c.Thm_Formalism_L2_FormalSeriesBounds_Sys_pure
import Theorems.hex_36.hex_16.Thm_Formalism_L2_FormalSeriesBounds_Sys_co_int
import Theorems.hex_dd.hex_51.Thm_Formalism_L2_FormalSeriesBounds_Sys_lift_mem
import Theorems.hex_46.hex_67.Thm_Formalism_L2_FormalSeriesBounds_Sys_lift_apply
import Theorems.hex_89.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_Sys_lift_zero
import Theorems.hex_2c.hex_82.Thm_Formalism_L2_FormalSeriesBounds_Cart_lift_apply
import Theorems.hex_b3.hex_90.Thm_Formalism_L2_FormalSeriesBounds_Cart_lift_mem
import Theorems.hex_99.hex_84.Thm_Formalism_L2_FormalSeriesBounds_Cart_lift_zero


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
variable {C : Type} [Field C] {V : VF C} {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (X : Cart V d I J) : StructEqAll X := by
  intro S
  have hz : V.Ge 0 (0 : C) := by
    show ((0 : ℝ) : WithTop ℝ) ≤ V.v 0
    rw [AddValuation.map_zero]
    exact le_top
  have hexp : ∀ a, ∃ h : ℕ → I ⊕ J → C, (∀ s n, V.Ge 0 (h s n)) ∧
      Fs V.l (S.cur a) = sumV (fun s => S.lift (h s)) := fun a =>
    Cart.expansionL (X := X) (L := S.lift) (fun h hh => S.lift_mem hh) (fun h => S.lift_zero h)
      (X.F_mem _ (S.mem a))
  choose H hHint hHeq using hexp
  refine ⟨fun s a b => if X.ty (Sum.inl b) = X.ty (Sum.inl a) + 1 + s then S.co (H a s) b else 0,
    fun i a κ => if X.ty (Sum.inr κ) = X.ty (Sum.inl a) + 1 + i then H a i (Sum.inr κ) else 0,
    ?_, ?_, ?_, ?_⟩
  · intro s a b
    beta_reduce
    split_ifs
    · exact S.co_int (hHint a s) b
    · exact hz
  · intro s a κ
    beta_reduce
    split_ifs
    · exact hHint a s (Sum.inr κ)
    · exact hz
  · intro s a b hb
    beta_reduce
    rw [if_neg hb]
  · intro a i n
    beta_reduce
    have pur : ∀ b (j : ℕ), X.ty n ≠ X.ty (Sum.inl b) + j → S.cur b j n = 0 :=
      fun b j h => S.pure b j n h
    have hl0 : ∀ k : ℕ, ((0 : C) ^ (V.l ^ k)) = 0 := fun k =>
      zero_pow (pow_ne_zero _ V.l_prime.ne_zero)
    by_cases hn : X.ty n = X.ty (Sum.inl a) + 1 + i
    · have e := congrFun (congrFun (hHeq a) i) n
      simp only [Fs, sumV] at e
      rw [e]
      simp only [Sys.lift_apply, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun b _ => ?_
        have hsi : s ≤ i := by simp at hs; omega
        split_ifs with hb
        · rfl
        · have hc : S.cur b (i - s) n = 0 := pur b (i - s) (by
            intro h'
            apply hb
            rw [Nat.cast_sub hsi, hn] at h'
            linear_combination -h')
          rw [hc, mul_zero, mul_zero]
      · rw [Finset.sum_eq_single i]
        · simp only [Nat.sub_self, const0, ↓reduceIte]
          rcases n with k | κ
          · rfl
          · simp only [Sum.elim_inr]
            rw [if_pos hn]
        · intro s hs hsi
          have hne : i - s ≠ 0 := by simp at hs; omega
          simp only [const0, if_neg hne]
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
    · have hL : S.cur a (i + 1) n = 0 := pur a (i + 1) (by
        intro h'
        apply hn
        rw [h']
        push_cast
        ring)
      rw [hL, mul_zero]
      symm
      rw [Finset.sum_eq_zero, zero_add]
      · rcases n with k | κ
        · rfl
        · simp only [Sum.elim_inr]
          rw [if_neg hn]
      · intro s hs
        have hsi : s ≤ i := by simp at hs; omega
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hb
        · have hc : S.cur b (i - s) n = 0 := pur b (i - s) (by
            intro h'
            apply hn
            rw [h', hb, Nat.cast_sub hsi]
            ring)
          rw [hc, mul_zero]
        · rw [hl0, zero_mul]
end Formalism.L2.FormalSeriesBounds
