-- Prove2me | solution 1 for Erdos195.no_universal_two_step_closure
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-12-15T04:50:48.278794+00:00
-- url     : https://prove2.me/submissions/a6b5cc5a-8bf9-46ea-9521-5a24e31185a5

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree
import Theorems.hex_a5.hex_1f.Thm_Erdos195_exists_treeLt_safe_iff

namespace E195NoTwoStep
open Erdos195

lemma two_pow_val_dvd (r : ℤ) : (2 : ℤ) ^ padicValInt 2 r ∣ r := by
  have := padicValInt_dvd (p := 2) r
  simpa using this

lemma le_val_of_dvd {d : ℤ} (hd : d ≠ 0) {n : ℕ} (h : (2 : ℤ) ^ n ∣ d) : n ≤ padicValInt 2 d := by
  have h' : ((2 : ℕ) : ℤ) ^ n ∣ d := by exact_mod_cast h
  rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) n d).1 h' with h0 | h0
  · exact absurd h0 hd
  · exact h0

lemma val2_eq {r : ℤ} {k : ℕ} (hr : r ≠ 0)
    (hdvd : (2 : ℤ) ^ k ∣ r) (hndvd : ¬ (2 : ℤ) ^ (k + 1) ∣ r) :
    padicValInt 2 r = k := by
  have h1 : k ≤ padicValInt 2 r := le_val_of_dvd hr hdvd
  have h2 : padicValInt 2 r ≤ k := by
    by_contra hlt
    have hle : k + 1 ≤ padicValInt 2 r := by omega
    exact hndvd ((pow_dvd_pow (2 : ℤ) hle).trans (two_pow_val_dvd r))
  omega

lemma val2_odd {r : ℤ} (h : r % 2 = 1) : padicValInt 2 r = 0 :=
  val2_eq (by omega) (by norm_num) (by
    rintro ⟨q, hq⟩; norm_num at hq; omega)

lemma idxOf_append_lt {α : Type*} [BEq α] [LawfulBEq α]
    (T : List α) (w x y : α) (hx : x ∈ T) (hy : y ∈ T)
    (hlt : T.idxOf x < T.idxOf y) : (T ++ [w]).idxOf x < (T ++ [w]).idxOf y := by
  induction T with
  | nil => simp at hx
  | cons z zs ih =>
    by_cases hxz : z = x
    · subst hxz
      by_cases hyz : z = y
      · subst hyz; simp at hlt
      · have hyb : (z == y) = false := beq_false_of_ne hyz
        simp [List.idxOf_cons, hyb]
    · by_cases hyz : z = y
      · subst hyz; simp [List.idxOf_cons] at hlt
      · have hxb : (z == x) = false := beq_false_of_ne hxz
        have hyb : (z == y) = false := beq_false_of_ne hyz
        simp only [List.cons_append, List.idxOf_cons, hxb, hyb, cond_false] at hlt ⊢
        have hx' : x ∈ zs := by
          rcases List.mem_cons.mp hx with rfl | h
          · exact absurd rfl hxz
          · exact h
        have hy' : y ∈ zs := by
          rcases List.mem_cons.mp hy with rfl | h
          · exact absurd rfl hyz
          · exact h
        have := ih hx' hy' (by omega)
        omega

lemma idxOf_lt_append_singleton {α : Type*} [BEq α] [LawfulBEq α]
    (T : List α) (w x : α) (hx : x ∈ T) (hw : w ∉ T) :
    (T ++ [w]).idxOf x < (T ++ [w]).idxOf w := by
  induction T with
  | nil => simp at hx
  | cons z zs ih =>
    have hzw : z ≠ w := fun h => hw (h ▸ List.mem_cons_self ..)
    have hwb : (z == w) = false := beq_false_of_ne hzw
    have hw' : w ∉ zs := fun h => hw (List.mem_cons_of_mem z h)
    by_cases hxz : z = x
    · subst hxz
      simp [List.idxOf_cons, hwb]
    · have hxb : (z == x) = false := beq_false_of_ne hxz
      simp only [List.cons_append, List.idxOf_cons, hxb, hwb, cond_false]
      have hx' : x ∈ zs := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hxz
        · exact h
      have := ih hx' hw'
      omega

lemma T0_bit_true (a b : ℤ) (ha : a ∈ ([0, -6, 14, -23] : List ℤ))
    (hb : b ∈ ([0, -6, 14, -23] : List ℤ))
    (hi : ([0, -6, 14, -23] : List ℤ).idxOf a < ([0, -6, 14, -23] : List ℤ).idxOf b) :
    bitOne b (padicValInt 2 (b - a)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exfalso; revert hi; decide
  · have hv : padicValInt 2 (-6 - 0) = 1 :=
      val2_eq (by omega) ⟨-3, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega)
    rw [hv]; unfold bitOne; norm_num
  · have hv : padicValInt 2 (14 - 0) = 1 :=
      val2_eq (by omega) ⟨7, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega)
    rw [hv]; unfold bitOne; norm_num
  · have hv : padicValInt 2 (-23 - 0) = 0 := val2_odd (by omega)
    rw [hv]; unfold bitOne; norm_num
  · exfalso; revert hi; decide
  · exfalso; revert hi; decide
  · have hv : padicValInt 2 (14 - (-6)) = 2 :=
      val2_eq (by omega) ⟨5, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega)
    rw [hv]; unfold bitOne; norm_num
  · have hv : padicValInt 2 (-23 - (-6)) = 0 := val2_odd (by omega)
    rw [hv]; unfold bitOne; norm_num
  · exfalso; revert hi; decide
  · exfalso; revert hi; decide
  · exfalso; revert hi; decide
  · have hv : padicValInt 2 (-23 - 14) = 0 := val2_odd (by omega)
    rw [hv]; unfold bitOne; norm_num
  · exfalso; revert hi; decide
  · exfalso; revert hi; decide
  · exfalso; revert hi; decide
  · exfalso; revert hi; decide

lemma not_safe_of_conflict (U : List ℤ) (a b a' b' : ℤ) (k : ℕ)
    (ha : a ∈ U) (hb : b ∈ U) (hi : U.idxOf a < U.idxOf b)
    (ht : 2 * b - a ∉ U) (hw : 3 * b - 2 * a ∉ U)
    (ha' : a' ∈ U) (hb' : b' ∈ U) (hi' : U.idxOf a' < U.idxOf b')
    (ht' : 2 * b' - a' ∉ U) (hw' : 3 * b' - 2 * a' ∉ U)
    (hv1 : padicValInt 2 (b - a) = k) (hv2 : padicValInt 2 (b' - a') = k)
    (hmod : a % 2 ^ k = a' % 2 ^ k)
    (hbit : ¬ (bitOne b k ↔ bitOne b' k)) :
    ¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) U := by
  intro hS
  have hC2 := ((exists_treeLt_safe_iff U).mp hS).2
  have hiff := hC2 a b a' b' ha hb hi ht hw ha' hb' hi' ht' hw' (by rw [hv1, hv2]) (by rw [hv1]; exact hmod)
  rw [hv1] at hiff
  exact hbit hiff

end E195NoTwoStep

open Erdos195 E195NoTwoStep

theorem solution :
    let T : List ℤ := [0, -6, 14, -23]
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) T) ∧
    (∀ e : ℤ, Even e → e ∉ T → ¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) (T ++ [e])) ∧
    (∀ a b : ℤ, a ∈ T → b ∈ T → T.idxOf a < T.idxOf b →
      2 * b - a ∉ T ∧ 3 * b - 2 * a ∉ T ∧
      ¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) (T ++ [3 * b - 2 * a, 2 * b - a])) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_treeLt_safe_iff]
    refine ⟨?_, ?_⟩
    · intro a b ha hb h2 _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb h2
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
    · intro a b a' b' ha hb hi _ _ ha' hb' hi' _ _ hval _
      have h1 := T0_bit_true a b ha hb hi
      have h2 := T0_bit_true a' b' ha' hb' hi'
      rw [hval] at h1 ⊢
      exact iff_of_true h1 h2
  · intro e ⟨m, hm⟩ heT hS
    have he : e = 2 * m := by omega
    have hC2 := ((exists_treeLt_safe_iff ([0, -6, 14, -23] ++ [e])).mp hS).2
    have h_m23_mem : (-23 : ℤ) ∈ [0, -6, 14, -23] ++ [e] := by simp
    have h_e_mem : e ∈ [0, -6, 14, -23] ++ [e] := by simp
    have h_m23_lt_e : ([0, -6, 14, -23] ++ [e]).idxOf (-23) < ([0, -6, 14, -23] ++ [e]).idxOf e :=
      idxOf_lt_append_singleton [0, -6, 14, -23] e (-23) (by simp) heT
    have h_2e_not : 2 * e - (-23) ∉ [0, -6, 14, -23] ++ [e] := by simp; omega
    have h_3e_not : 3 * e - 2 * (-23) ∉ [0, -6, 14, -23] ++ [e] := by simp; omega
    have hv_e : padicValInt 2 (e - (-23)) = 0 := val2_odd (by omega)
    have hbit_e : ¬ bitOne e 0 := by unfold bitOne; omega
    by_cases he46 : e = -46
    · have hiff := hC2 (-6) (-23) (-23) e (by simp) h_m23_mem
        (idxOf_append_lt [0, -6, 14, -23] e (-6) (-23) (by simp) (by simp) (by decide))
        (by simp; omega) (by simp; omega)
        h_m23_mem h_e_mem h_m23_lt_e h_2e_not h_3e_not
        (by rw [hv_e, val2_odd (by omega)])
        (by rw [val2_odd (by omega)]; norm_num)
      rw [val2_odd (by omega)] at hiff
      exact hbit_e (hiff.mp (by unfold bitOne; norm_num))
    · have hiff := hC2 0 (-23) (-23) e (by simp) h_m23_mem
        (idxOf_append_lt [0, -6, 14, -23] e 0 (-23) (by simp) (by simp) (by decide))
        (by simp; omega) (by simp; omega)
        h_m23_mem h_e_mem h_m23_lt_e h_2e_not h_3e_not
        (by rw [hv_e, val2_odd (by omega)])
        (by rw [val2_odd (by omega)]; norm_num)
      rw [val2_odd (by omega)] at hiff
      exact hbit_e (hiff.mp (by unfold bitOne; norm_num))
  · intro a b ha hb hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exfalso; revert hi; decide
    · refine ⟨by decide, by decide, ?_⟩
      exact not_safe_of_conflict _ 0 (-23) (-23) (-18) 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (val2_odd (by omega)) (val2_odd (by omega)) (by norm_num) (by unfold bitOne; norm_num)
    · refine ⟨by decide, by decide, ?_⟩
      exact not_safe_of_conflict _ 0 (-23) (-23) 42 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (val2_odd (by omega)) (val2_odd (by omega)) (by norm_num) (by unfold bitOne; norm_num)
    · refine ⟨by decide, by decide, ?_⟩
      exact not_safe_of_conflict _ (-6) 14 14 (-46) 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (val2_eq (by omega) ⟨5, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega))
        (val2_eq (by omega) ⟨-15, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega))
        (by norm_num) (by unfold bitOne; norm_num)
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · refine ⟨by decide, by decide, ?_⟩
      exact not_safe_of_conflict _ 0 (-23) (-23) 54 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (val2_odd (by omega)) (val2_odd (by omega)) (by norm_num) (by unfold bitOne; norm_num)
    · refine ⟨by decide, by decide, ?_⟩
      exact not_safe_of_conflict _ 0 (-6) (-6) (-40) 1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (val2_eq (by omega) ⟨-3, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega))
        (val2_eq (by omega) ⟨-17, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega))
        (by norm_num) (by unfold bitOne; norm_num)
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · refine ⟨by decide, by decide, ?_⟩
      exact not_safe_of_conflict _ 0 (-6) (-6) (-60) 1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (val2_eq (by omega) ⟨-3, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega))
        (val2_eq (by omega) ⟨-27, by norm_num⟩ (by rintro ⟨q, hq⟩; norm_num at hq; omega))
        (by norm_num) (by unfold bitOne; norm_num)
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
