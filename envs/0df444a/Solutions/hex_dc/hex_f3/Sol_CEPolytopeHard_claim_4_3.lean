-- Prove2me | solution 1 for CEPolytopeHard.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:27:15.623497+00:00
-- url     : https://prove2.me/submissions/d9634c60-f295-40bb-ac92-d295873265f2

import Mathlib
import Definitions.hex_14.hex_6e.Def_CEPolytopeHard_pm
set_option autoImplicit false
namespace CEPolytopeHard.CIB
open CEPolytopeHard
lemma sum_Icc_shift (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
lemma zp (j : ℕ) : (4 : ℝ) ^ (-((j : ℕ) : ℤ)) = ((4 : ℝ) ^ j)⁻¹ := by
  rw [zpow_neg, zpow_natCast]
lemma pm_eq (m : ℕ) (x : ℝ) :
    pm m x = x - ∑ i ∈ Finset.range m, ((4 : ℝ) ^ (i + 1))⁻¹ * tent^[i + 1] x := by
  unfold pm
  rw [sum_Icc_shift m (fun j => (4 : ℝ) ^ (-(j : ℤ)) * tent^[j] x)]
  congr 1
lemma pm_succ (m : ℕ) (x : ℝ) :
    pm (m + 1) x = x - tent x / 2 + pm m (tent x) / 4 := by
  rw [pm_eq, pm_eq, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range m, ((4 : ℝ) ^ (i + 1 + 1))⁻¹ * tent^[i + 1 + 1] x =
      ((4 : ℝ) ^ (i + 1))⁻¹ * tent^[i + 1] (tent x) / 4 := by
    intro i _
    rw [Function.iterate_succ_apply, pow_succ (4 : ℝ) (i + 1)]
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  simp only [zero_add, pow_one, Function.iterate_one]
  ring
lemma tent_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tent x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  unfold tent
  constructor
  · exact le_min (by linarith) (by linarith)
  · rcases le_total x (1/2) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
lemma tent_le {x : ℝ} (h : x ≤ 1 / 2) : tent x = 2 * x := by
  unfold tent; exact min_eq_left (by linarith)
lemma tent_ge {x : ℝ} (h : 1 / 2 ≤ x) : tent x = 2 * (1 - x) := by
  unfold tent; exact min_eq_right (by linarith)
lemma two_pow_pos' (m : ℕ) : (0 : ℝ) < 2 ^ m := by positivity
lemma clause2 (m : ℕ) : ∀ j : ℕ, j < 2 ^ m → ∀ x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m),
      pm m x - x ^ 2 = (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x) := by
  induction m with
  | zero =>
    intro j hj x _
    have : j = 0 := by simpa using hj
    subst this
    simp [pm]; ring
  | succ m ih =>
    intro j hj x hx
    have hP : (0 : ℝ) < 2 ^ m := two_pow_pos' m
    have h2 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    by_cases hjm : j < 2 ^ m
    · 
      have hjr : (j : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hjm
      have hxle : x ≤ 1 / 2 := by
        calc x ≤ ((j : ℝ) + 1) / (2 * 2 ^ m) := hx2
          _ ≤ 2 ^ m / (2 * 2 ^ m) := by gcongr
          _ = 1 / 2 := by field_simp
      rw [pm_succ, tent_le hxle]
      have hmem : 2 * x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m) := by
        constructor
        · rw [div_le_iff₀ hP]; rw [div_le_iff₀ (by positivity)] at hx1; linarith
        · rw [le_div_iff₀ hP]; rw [le_div_iff₀ (by positivity)] at hx2; linarith
      have := ih j hjm (2 * x) hmem
      have e : pm m (2 * x) = (2 * x) ^ 2 + (2 * x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - 2 * x) := by
        linarith
      rw [e]; field_simp; ring
    · 
      push_neg at hjm
      have hj2 : j < 2 * 2 ^ m := by rw [pow_succ] at hj; omega
      set j' := 2 * 2 ^ m - 1 - j with hj'
      have hj'lt : j' < 2 ^ m := by omega
      have hjr : (2 ^ m : ℝ) ≤ j := by exact_mod_cast hjm
      have hxge : 1 / 2 ≤ x := by
        calc (1 : ℝ) / 2 = 2 ^ m / (2 * 2 ^ m) := by field_simp
          _ ≤ (j : ℝ) / (2 * 2 ^ m) := by gcongr
          _ ≤ x := hx1
      have hj'r : (j' : ℝ) = 2 * 2 ^ m - 1 - j := by
        rw [hj']; push_cast [Nat.cast_sub (by omega : 1 + j ≤ 2 * 2 ^ m)]
        rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ 2 * 2 ^ m)]; push_cast; ring
      rw [pm_succ, tent_ge hxge]
      have hmem : 2 * (1 - x) ∈ Set.Icc ((j' : ℝ) / 2 ^ m) (((j' : ℝ) + 1) / 2 ^ m) := by
        rw [hj'r]
        constructor
        · rw [div_le_iff₀ hP]; rw [le_div_iff₀ (by positivity)] at hx2; linarith
        · rw [le_div_iff₀ hP]; rw [div_le_iff₀ (by positivity)] at hx1; linarith
      have := ih j' hj'lt _ hmem
      rw [hj'r] at this
      have e : pm m (2 * (1 - x)) = (2 * (1 - x)) ^ 2 + (2 * (1 - x) - (2 * 2 ^ m - 1 - (j : ℝ)) / 2 ^ m) *
          ((2 * 2 ^ m - 1 - (j : ℝ) + 1) / 2 ^ m - 2 * (1 - x)) := by linarith
      rw [e]; field_simp; ring
theorem main (m : ℕ) :
    (∀ j : ℕ, j ≤ 2 ^ m → pm m ((j : ℝ) / 2 ^ m) = ((j : ℝ) / 2 ^ m) ^ 2) ∧
    (∀ j : ℕ, j < 2 ^ m → ∀ x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m),
      pm m x - x ^ 2 = (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ pm m x ∧ pm m x ≤ x ^ 2 + (4 : ℝ) ^ (-((m : ℤ) + 1)) := by
  have hP : (0 : ℝ) < 2 ^ m := two_pow_pos' m
  refine ⟨?_, clause2 m, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j (2 ^ m) with h | h
    · have := clause2 m j h ((j : ℝ) / 2 ^ m)
        ⟨le_refl _, by gcongr; linarith⟩
      rw [sub_self, zero_mul] at this; linarith
    · have hj : j = 2 ^ m := le_antisymm hj h
      subst hj
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hm1 : ((2 ^ m - 1 : ℕ) : ℝ) = 2 ^ m - 1 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      have hx1 : ((2 ^ m : ℕ) : ℝ) / 2 ^ m = 1 := by push_cast; field_simp
      have := clause2 m (2 ^ m - 1) (by omega) 1 (by
        rw [hm1]; constructor
        · rw [div_le_iff₀ hP]; linarith
        · rw [le_div_iff₀ hP]; linarith)
      rw [hm1, show ((2 : ℝ) ^ m - 1 + 1) / 2 ^ m = 1 by field_simp; ring] at this
      rw [hx1]; simp at this ⊢; linarith
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    set k := ⌊x * 2 ^ m⌋₊ with hk
    set j := min k (2 ^ m - 1) with hjdef
    have h1' : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hj : j < 2 ^ m := by omega
    have hjle : (j : ℝ) ≤ x * 2 ^ m := by
      have : (j : ℝ) ≤ k := by exact_mod_cast min_le_left _ _
      exact this.trans (Nat.floor_le (by positivity))
    have hjge : x * 2 ^ m ≤ (j : ℝ) + 1 := by
      rcases le_total k (2 ^ m - 1) with hh | hh
      · rw [hjdef, min_eq_left hh]; exact (Nat.lt_floor_add_one _).le
      · rw [hjdef, min_eq_right hh]
        push_cast [Nat.cast_sub h1']
        have : x * 2 ^ m ≤ 2 ^ m := by nlinarith
        linarith
    have hmem : x ∈ Set.Icc ((j : ℝ) / 2 ^ m) (((j : ℝ) + 1) / 2 ^ m) :=
      ⟨by rw [div_le_iff₀ hP]; linarith, by rw [le_div_iff₀ hP]; linarith⟩
    have e := clause2 m j hj x hmem
    obtain ⟨ha, hb⟩ := hmem
    have h4 : (4 : ℝ) ^ (-((m : ℤ) + 1)) = (1 / (2 ^ m)) ^ 2 / 4 := by
      rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      field_simp; ring
    rw [h4]
    have hw : ((j : ℝ) + 1) / 2 ^ m - (j : ℝ) / 2 ^ m = 1 / 2 ^ m := by ring
    constructor
    · have : 0 ≤ (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · have : (x - (j : ℝ) / 2 ^ m) * (((j : ℝ) + 1) / 2 ^ m - x) ≤ (1 / 2 ^ m) ^ 2 / 4 := by
        rw [← hw]; nlinarith [sq_nonneg (x - (j : ℝ) / 2 ^ m - (((j : ℝ) + 1) / 2 ^ m - x))]
      linarith
end CEPolytopeHard.CIB
namespace CEPolytopeHard.CIB
open CEPolytopeHard
lemma pm_zero (x : ℝ) : pm 0 x = x := by simp [pm]
lemma pm_left (k : ℕ) {u : ℝ} (h : u ≤ 1 / 2) : pm (k + 1) u = pm k (2 * u) / 4 := by
  rw [pm_succ, tent_le h]; ring
lemma pm_right (k : ℕ) {u : ℝ} (h : 1 / 2 ≤ u) :
    pm (k + 1) u = 2 * u - 1 + pm k (2 * (1 - u)) / 4 := by
  rw [pm_succ, tent_ge h]; ring
lemma mono (k : ℕ) : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    pm k u ≤ pm k v ∧ 2 * u - pm k u ≤ 2 * v - pm k v := by
  induction k with
  | zero => intro u v _ huv _; simp only [pm_zero]; constructor <;> linarith
  | succ k ih =>
    have L : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 / 2 →
        pm (k + 1) u ≤ pm (k + 1) v ∧ 2 * u - pm (k + 1) u ≤ 2 * v - pm (k + 1) v := by
      intro u v hu huv hv
      rw [pm_left k (huv.trans hv), pm_left k hv]
      obtain ⟨h1, h2⟩ := ih (2 * u) (2 * v) (by linarith) (by linarith) (by linarith)
      constructor <;> linarith
    have R : ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → v ≤ 1 →
        pm (k + 1) u ≤ pm (k + 1) v ∧ 2 * u - pm (k + 1) u ≤ 2 * v - pm (k + 1) v := by
      intro u v hu huv hv
      rw [pm_right k hu, pm_right k (hu.trans huv)]
      obtain ⟨h1, h2⟩ := ih (2 * (1 - v)) (2 * (1 - u)) (by linarith) (by linarith) (by linarith)
      constructor <;> linarith
    intro u v hu huv hv
    rcases le_total v (1 / 2) with h | h
    · exact L u v hu huv h
    rcases le_total u (1 / 2) with h' | h'
    · obtain ⟨a1, a2⟩ := L u (1 / 2) hu h' le_rfl
      obtain ⟨b1, b2⟩ := R (1 / 2) v le_rfl h hv
      constructor <;> linarith
    · exact R u v h' huv hv
lemma lower (k : ℕ) : ∀ w : ℕ → ℝ, (∀ j ≤ k, w j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ j < k, w (j + 1) ≤ 2 * w j ∧ w (j + 1) ≤ 2 * (1 - w j)) →
    ∑ j ∈ Finset.range k, ((4 : ℝ) ^ (j + 1))⁻¹ * w (j + 1) ≤ w 0 - pm k (w 0) := by
  induction k with
  | zero => intro w _ _; simp [pm_zero]
  | succ k ih =>
    intro w hw hc
    have ih' := ih (fun j => w (j + 1)) (fun j hj => hw (j + 1) (by omega))
      (fun j hj => hc (j + 1) (by omega))
    rw [Finset.sum_range_succ']
    have e : ∀ j ∈ Finset.range k, ((4 : ℝ) ^ (j + 1 + 1))⁻¹ * w (j + 1 + 1) =
        (((4 : ℝ) ^ (j + 1))⁻¹ * w (j + 1 + 1)) / 4 := by
      intro j _; rw [pow_succ (4 : ℝ) (j + 1)]; field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, pm_succ]
    have hw0 := hw 0 (by omega)
    have hw1 := hw 1 (by omega)
    obtain ⟨c1, c2⟩ := hc 0 (by omega)
    have hT := tent_mem hw0
    have hle : w 1 ≤ tent (w 0) := by unfold tent; exact le_min c1 c2
    obtain ⟨_, m2⟩ := mono k (w 1) (tent (w 0)) hw1.1 hle hT.2
    simp only [zero_add, pow_one] at *
    linarith
lemma iter_mem (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tent^[j] x ∈ Set.Icc (0 : ℝ) 1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact tent_mem ih
lemma sum_fin (m : ℕ) (W : ℕ → ℝ) (w : Fin (m + 1) → ℝ) (hW : ∀ j : Fin (m + 1), w j = W j.val) :
    ∑ j : Fin m, (4 : ℝ) ^ (-((j.val : ℤ) + 1)) * w j.succ =
      ∑ j ∈ Finset.range m, ((4 : ℝ) ^ (j + 1))⁻¹ * W (j + 1) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hW, Fin.val_succ, zpow_neg, show ((j.val : ℤ) + 1) = ((j.val + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
theorem c43 (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t : ℝ | ∃ w : Fin (m + 1) → ℝ, InPoly13 m x t w} (pm m x) ∧
    InPoly13 m x (pm m x) (fun j => tent^[j.val] x) := by
  have hsum : ∑ j : Fin m, (4 : ℝ) ^ (-((j.val : ℤ) + 1)) * (fun j : Fin (m + 1) => tent^[j.val] x) j.succ
      = x - pm m x := by
    rw [sum_fin m (fun j => tent^[j] x) _ (fun j => rfl), pm_eq]; ring
  have hmem : InPoly13 m x (pm m x) (fun j => tent^[j.val] x) := by
    obtain ⟨h0, h1⟩ := hx
    have hb := ((main m).2.2 x ⟨h0, h1⟩).1
    have hnn : 0 ≤ ∑ i ∈ Finset.range m, ((4 : ℝ) ^ (i + 1))⁻¹ * tent^[i + 1] x :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (iter_mem (i + 1) ⟨h0, h1⟩).1
    refine ⟨h0, h1, by nlinarith, ?_, by simp, fun j => iter_mem _ ⟨h0, h1⟩, fun j => ?_, ?_⟩
    · rw [pm_eq]; linarith
    · simp only [Fin.val_succ, Fin.val_castSucc]
      rw [Function.iterate_succ_apply']
      exact ⟨min_le_left _ _, min_le_right _ _⟩
    · rw [hsum]; linarith
  refine ⟨⟨⟨_, hmem⟩, ?_⟩, hmem⟩
  rintro t ⟨w, hw⟩
  obtain ⟨h0, h1, _, _, hw0, hb, hc, ht⟩ := hw
  set W : ℕ → ℝ := fun j => if h : j < m + 1 then w ⟨j, h⟩ else 0 with hWdef
  have hWw : ∀ j : Fin (m + 1), w j = W j.val := by
    intro j; simp only [hWdef, dif_pos j.isLt]
  have hW0 : W 0 = x := by simp only [hWdef, dif_pos (show 0 < m + 1 by omega)]; exact hw0
  have key := lower m W (fun j hj => by
      rcases j with _ | j
      · rw [hW0]; exact ⟨h0, h1⟩
      · have := hb ⟨j, by omega⟩
        simp only [hWdef, dif_pos (show j + 1 < m + 1 by omega)]
        exact this)
    (fun j hj => by
      have := hc ⟨j, hj⟩
      simp only [hWdef, dif_pos (show j + 1 < m + 1 by omega), dif_pos (show j < m + 1 by omega)]
      exact this)
  rw [sum_fin m W w hWw] at ht
  rw [hW0] at key
  linarith
end CEPolytopeHard.CIB
open CEPolytopeHard in
theorem solution (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t : ℝ | ∃ w : Fin (m + 1) → ℝ, InPoly13 m x t w} (pm m x) ∧
    InPoly13 m x (pm m x) (fun j => tent^[j.val] x) :=
  CEPolytopeHard.CIB.c43 m x hx
