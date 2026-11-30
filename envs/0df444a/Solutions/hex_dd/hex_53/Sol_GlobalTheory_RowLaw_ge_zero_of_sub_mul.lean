-- Prove2me | solution 1 for GlobalTheory.RowLaw.ge_zero_of_sub_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:46:21.875055+00:00
-- url     : https://prove2.me/submissions/6f31c007-f73d-4bcb-af0a-ef864e162e4f

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_9b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGaugeBilinearTermOfTypeNe
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_RowLaw_ge_zero_of_pow_eq_one
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace GlobalTheory.RowLaw
theorem _root_.solution (V : VF C) {N : ℕ} (hN : V.v (N : C) = 0) {a b z : C} (ha : a ^ N = 1)
    (hb : b ^ N = 1) (hab : a ≠ b) (hz : V.Ge 0 ((a - b) * z)) : V.Ge 0 z := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, V.v.map_zero] at hN
    exact WithTop.top_ne_zero hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hbi := ge_zero_of_pow_eq_one V hN0 hb
  set η := a * b ^ n with hη
  have hηN : η ^ (n + 1) = 1 := by
    rw [hη, mul_pow, ← pow_mul, mul_comm n, pow_mul]
    simp only [Nat.succ_eq_add_one] at ha hb
    rw [ha, hb, one_pow, one_mul]
  have hb' : b * b ^ n = 1 := by rw [← pow_succ']; exact hb
  have hη1 : η - 1 = b ^ n * (a - b) := by rw [hη, ← hb']; ring
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb'
  have hne : η - 1 ≠ 0 := by
    rw [hη1]; exact mul_ne_zero (pow_ne_zero _ hb0) (sub_ne_zero.2 hab)
  have hsum : ∑ i ∈ Finset.range (n + 1), η ^ i = 0 := by
    have := geom_sum_mul η (n + 1)
    rw [hηN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right hne
  have hηi := ge_zero_of_pow_eq_one V (Nat.succ_ne_zero n) hηN
  have hS : V.Ge 0 (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i, η ^ j) :=
    VF.Ge.sum fun i _ => VF.Ge.sum fun j _ => hηi.pow j
  have hE : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i, η ^ j) * (η - 1) = -((n + 1 : ℕ) : C) := by
    rw [Finset.sum_mul]
    simp only [geom_sum_mul, Finset.sum_sub_distrib, hsum]
    simp
  have hfin : V.Ge 0 (((n + 1 : ℕ) : C) * z) := by
    have := (hS.mul_int ((hbi.pow n).mul_int hz)).neg
    convert this using 1
    rw [← mul_assoc (b ^ n), ← hη1, ← mul_assoc, hE]
    ring
  unfold VF.Ge at hfin ⊢
  rw [V.v.map_mul] at hfin
  simp only [Nat.succ_eq_add_one] at hN
  rwa [hN, zero_add] at hfin
end GlobalTheory.RowLaw
