-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.pow_l_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:49.24782+00:00
-- url     : https://prove2.me/submissions/3c918ebd-8688-4438-888b-22780b123d08

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKey
open RowTiePE0
section Val
variable {C : Type} [Field C] {V : VF C}
private lemma le_v_finset_sum_of_forall_le {ι : Type} (S : Finset ι) (f : ι → C) (c : WithTop ℝ)
    (h : ∀ i ∈ S, c ≤ V.v (f i)) : c ≤ V.v (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AddValuation.map_zero]; exact le_top
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_min (h a (Finset.mem_insert_self a S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    exact AddValuation.map_add _ _ _
private lemma le_v_pow_sub_pow_of_le_v_sub {s t : C} (hs : (0 : WithTop ℝ) ≤ V.v s) (ht : (0 : WithTop ℝ) ≤ V.v t)
    {c : WithTop ℝ} (h : c ≤ V.v (s - t)) (i : ℕ) : c ≤ V.v (s ^ i - t ^ i) := by
  rw [← geom_sum₂_mul, AddValuation.map_mul]
  have h0 : (0 : WithTop ℝ) ≤ V.v (∑ j ∈ Finset.range i, s ^ j * t ^ (i - 1 - j)) := by
    apply le_v_finset_sum_of_forall_le
    intro j _
    rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow]
    exact add_nonneg (nsmul_nonneg hs _) (nsmul_nonneg ht _)
  calc c = 0 + c := (zero_add c).symm
    _ ≤ _ := add_le_add h0 h
end Val
section Main
end Main
end RowTiePKey
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution {s t : C} (hs : V.Ge 0 s) (ht : V.Ge 0 t) {r : ℝ} (hr : 0 ≤ r) (h : V.Ge r (s - t)) :
    V.Ge (r + min 1 r) (s ^ V.l - t ^ V.l) := by
  unfold VF.Ge at hs ht h ⊢
  have hs0 : (0 : WithTop ℝ) ≤ V.v s := by simpa using hs
  have ht0 : (0 : WithTop ℝ) ≤ V.v t := by simpa using ht
  have e : ∑ i ∈ Finset.range V.l, t ^ i * t ^ (V.l - 1 - i) = (V.l : C) * t ^ (V.l - 1) := by
    have hc : ∀ i ∈ Finset.range V.l, t ^ i * t ^ (V.l - 1 - i) = t ^ (V.l - 1) := by
      intro i hi
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have key : ∑ i ∈ Finset.range V.l, s ^ i * t ^ (V.l - 1 - i)
      = (V.l : C) * t ^ (V.l - 1) + ∑ i ∈ Finset.range V.l, (s ^ i - t ^ i) * t ^ (V.l - 1 - i) := by
    rw [← e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hd : V.v (s ^ V.l - t ^ V.l)
      = V.v (s - t) + V.v (∑ i ∈ Finset.range V.l, s ^ i * t ^ (V.l - 1 - i)) := by
    rw [← geom_sum₂_mul, AddValuation.map_mul]
    exact add_comm _ _
  have hA : (1 : WithTop ℝ) ≤ V.v ((V.l : C) * t ^ (V.l - 1)) := by
    rw [AddValuation.map_mul, V.4]
    calc (1 : WithTop ℝ) = 1 + 0 := (add_zero 1).symm
      _ ≤ 1 + V.v (t ^ (V.l - 1)) :=
        add_le_add le_rfl (show (0 : WithTop ℝ) ≤ V.v (t ^ (V.l - 1)) by
          rw [AddValuation.map_pow]; exact nsmul_nonneg ht0 _)
  have hB : (r : WithTop ℝ) ≤ V.v (∑ i ∈ Finset.range V.l, (s ^ i - t ^ i) * t ^ (V.l - 1 - i)) := by
    apply le_v_finset_sum_of_forall_le
    intro i _
    rw [AddValuation.map_mul]
    calc (r : WithTop ℝ) = r + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add (le_v_pow_sub_pow_of_le_v_sub hs0 ht0 h i)
        (show (0 : WithTop ℝ) ≤ V.v (t ^ (V.l - 1 - i)) by
          rw [AddValuation.map_pow]; exact nsmul_nonneg ht0 _)
  have hG : ((min 1 r : ℝ) : WithTop ℝ) ≤ V.v (∑ i ∈ Finset.range V.l, s ^ i * t ^ (V.l - 1 - i)) := by
    rw [key]
    refine le_trans ?_ (AddValuation.map_add _ _ _)
    rw [WithTop.coe_min, WithTop.coe_one]
    exact min_le_min hA hB
  rw [hd, WithTop.coe_add]
  exact add_le_add h hG
end Formalism.L2.FormalSeriesBounds.RowTiePKey
