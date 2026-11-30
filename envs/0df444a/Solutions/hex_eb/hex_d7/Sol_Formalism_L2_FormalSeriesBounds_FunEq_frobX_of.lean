-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.frobX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:47:03.276552+00:00
-- url     : https://prove2.me/submissions/cb0be27c-e9cd-4d2e-8296-e4711a4d1ea2

import Definitions.hex_9e.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroRestrictPoints
import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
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


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}
private theorem v_natCast_nonneg_of_vf (V : VF C) (m : ℕ) : 0 ≤ V.v (m : C) := by
  induction m with
  | zero => simp [AddValuation.map_zero]
  | succ m ih =>
    rw [Nat.cast_succ]
    refine le_trans (le_min ih ?_) (AddValuation.map_add _ _ _)
    rw [AddValuation.map_one]
private theorem v_intCast_nonneg' (V : VF C) (a : ℤ) : 0 ≤ V.v (a : C) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [Int.cast_natCast]
    exact v_natCast_nonneg_of_vf V m
  · rw [Int.cast_neg, Int.cast_natCast, AddValuation.map_neg]
    exact v_natCast_nonneg_of_vf V m
private theorem v_natCast_nonpos_of_not_dvd (V : VF C) (n : ℕ) (hn : ¬ V.l ∣ n) : V.v (n : C) ≤ 0 := by
  by_contra hlt
  push_neg at hlt
  have hcop : Nat.Coprime n V.l :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd V.l_prime).mpr hn)
  have hb := Nat.gcd_eq_gcd_ab n V.l
  rw [hcop.gcd_eq_one, Nat.cast_one] at hb
  have h1 : (1 : C) = (n : C) * (Nat.gcdA n V.l : C) + (V.l : C) * (Nat.gcdB n V.l : C) := by
    have := congrArg (fun z : ℤ => (z : C)) hb
    exact_mod_cast this
  have h01 : (0 : WithTop ℝ) < 1 := by
    rw [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_lt_coe]
    exact one_pos
  have ha : 0 < V.v ((n : C) * (Nat.gcdA n V.l : C)) := by
    rw [AddValuation.map_mul]
    exact add_pos_of_pos_of_nonneg hlt (v_intCast_nonneg' V _)
  have hb' : 0 < V.v ((V.l : C) * (Nat.gcdB n V.l : C)) := by
    rw [AddValuation.map_mul, V.v_l]
    exact add_pos_of_pos_of_nonneg h01 (v_intCast_nonneg' V _)
  have := lt_of_lt_of_le (lt_min ha hb') (AddValuation.map_add _ _ _)
  rw [← h1, AddValuation.map_one] at this
  exact lt_irrefl _ this
end Formalism.L2.FormalSeriesBounds.FunEq
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution {f : PS C 3 dd} (hi : IntS V f) (hd : FrobD V f) : FrobX V f := by
  unfold FrobD MaximalIdealCongruence.MMS at hd
  rintro p ⟨j, hj⟩
  have hp0 : p ((0 : Fin 3), j) ≠ 0 := by
    intro h
    rw [h] at hj
    exact hj (dvd_zero _)
  have h := hd j (p - Finsupp.single ((0 : Fin 3), j) 1)
  have hle : Finsupp.single ((0 : Fin 3), j) 1 ≤ p := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr hp0
  rw [MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hle] at h
  have hn : ((((p - Finsupp.single ((0 : Fin 3), j) 1 : Fin 3 × Fin dd →₀ ℕ) ((0 : Fin 3), j)) : ℕ) : C) + 1 =
      (p ((0 : Fin 3), j) : C) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp0)
  rw [hn] at h
  unfold VF.MM at h ⊢
  rw [AddValuation.map_mul] at h
  by_contra hc
  push_neg at hc
  have := add_le_add hc (v_natCast_nonpos_of_not_dvd V _ hj)
  rw [add_zero] at this
  exact absurd h (not_lt.mpr this)
end Formalism.L2.FormalSeriesBounds.FunEq
