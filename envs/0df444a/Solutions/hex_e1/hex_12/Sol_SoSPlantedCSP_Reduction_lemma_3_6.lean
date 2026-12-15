-- Prove2me | solution 1 for SoSPlantedCSP.Reduction.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:50:04.266878+00:00
-- url     : https://prove2.me/submissions/1097639e-de97-4ae0-a124-13072d35b8f8

import Mathlib
import Definitions.hex_f5.hex_f6.Def_SoSPlantedCSP_Reduction_Machine
import Definitions.hex_1a.hex_db.Def_SoSPlantedCSP_Reduction_KXOR
import Definitions.hex_fe.hex_46.Def_SoSPlantedCSP_Reduction_IO


open Finset

theorem sum_prod_one {α : Type*} [Fintype α] : ∀ (t : ℕ) (p : Fin t → α → ℝ),
    (∀ i, ∑ y, p i y = 1) → ∑ x : Fin t → α, ∏ i, p i (x i) = 1 := by
  intro t p hp
  have := Finset.prod_univ_sum (fun i : Fin t => (Finset.univ : Finset α)) (fun i y => p i y)
  simp only [hp, Finset.prod_const_one] at this
  simpa [Fintype.piFinset_univ] using this.symm

theorem l1_prod {α : Type*} [Fintype α] : ∀ (t : ℕ) (p q : Fin t → α → ℝ),
    (∀ i y, 0 ≤ p i y) → (∀ i y, 0 ≤ q i y) → (∀ i, ∑ y, p i y = 1) → (∀ i, ∑ y, q i y = 1) →
    ∑ x : Fin t → α, |∏ i, p i (x i) - ∏ i, q i (x i)| ≤ ∑ i, ∑ y, |p i y - q i y| := by
  intro t
  induction t with
  | zero => intro p q _ _ _ _; simp
  | succ n ih =>
    intro p q hp hq sp sq
    have e1 := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => α))
      (fun z => |∏ i, p i (Fin.consEquiv (fun _ : Fin (n+1) => α) z i) - ∏ i, q i (Fin.consEquiv (fun _ : Fin (n+1) => α) z i)|)
      (fun x : Fin (n+1) → α => |∏ i, p i (x i) - ∏ i, q i (x i)|) (fun z => rfl)
    rw [← e1]
    simp only [Fin.consEquiv_apply]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    set P := fun x : Fin n → α => ∏ i : Fin n, p i.succ (x i)
    set Q := fun x : Fin n → α => ∏ i : Fin n, q i.succ (x i)
    have hP : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg fun i _ => hp _ _
    have hQ : ∀ x, 0 ≤ Q x := fun x => Finset.prod_nonneg fun i _ => hq _ _
    have hPs : ∑ x, P x = 1 := sum_prod_one n (fun i => p i.succ) (fun i => sp _)
    have hQs : ∑ x, Q x = 1 := sum_prod_one n (fun i => q i.succ) (fun i => sq _)
    have ih' := ih (fun i => p i.succ) (fun i => q i.succ) (fun i y => hp _ _) (fun i y => hq _ _)
      (fun i => sp _) (fun i => sq _)
    rw [Fin.sum_univ_succ]
    calc ∑ y, ∑ x, |p 0 y * P x - q 0 y * Q x|
        ≤ ∑ y, ∑ x, (p 0 y * |P x - Q x| + |p 0 y - q 0 y| * Q x) := by
          apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro x _
          have : p 0 y * P x - q 0 y * Q x = p 0 y * (P x - Q x) + (p 0 y - q 0 y) * Q x := by ring
          rw [this]
          calc _ ≤ |p 0 y * (P x - Q x)| + |(p 0 y - q 0 y) * Q x| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hp 0 y), abs_of_nonneg (hQ x)]
      _ = (∑ y, p 0 y) * ∑ x, |P x - Q x| + (∑ y, |p 0 y - q 0 y|) * ∑ x, Q x := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ _ := by rw [sp 0, hQs]; linarith

open Finset

namespace E90

noncomputable def da (eh : ℝ) : ℝ := (1 + eh) / (2 * eh)
noncomputable def dc (eh : ℝ) : ℝ := (1 - eh) / (2 * eh)
noncomputable def dd (eh : ℝ) (t : ℕ) : ℝ := eh / (2 * t)

noncomputable def Ac (e a : ℝ) (xr : ℕ → ℝ) (n : ℕ) : ℝ := a * ∏ k ∈ range n, (1 + e * xr k)
noncomputable def Bc (e c : ℝ) (xr : ℕ → ℝ) (n : ℕ) : ℝ := c * ∏ k ∈ range n, (1 - e * xr k)

theorem da_pos {eh : ℝ} (h0 : 0 < eh) : 0 < da eh := by unfold da; positivity
theorem dc_pos {eh : ℝ} (h0 : 0 < eh) (h1 : eh < 1) : 0 < dc eh := by
  unfold dc; apply div_pos <;> linarith
theorem da_sub_dc {eh : ℝ} (h0 : 0 < eh) : da eh - dc eh = 1 := by
  unfold da dc; field_simp; ring

theorem dd_nonneg {eh : ℝ} (h0 : 0 < eh) (t : ℕ) : 0 ≤ dd eh t := by unfold dd; positivity
theorem dd_lt_one {eh : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (t : ℕ) : dd eh t < 1 := by
  unfold dd
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have : (1:ℝ) ≤ t := by exact_mod_cast ht
    rw [div_lt_one (by positivity)]; nlinarith
theorem dd_mul {eh : ℝ} (t : ℕ) (ht : 0 < t) : 2 * t * dd eh t = eh := by
  unfold dd; have : (t:ℝ) ≠ 0 := by positivity
  field_simp

theorem G_pos {eh : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (t m : ℕ) (hm : m ≤ t) :
    0 < da eh * (1 - dd eh t) ^ m - dc eh * (1 + dd eh t) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [da_sub_dc h0]
  have ht : 0 < t := lt_of_lt_of_le hm0 hm
  set δ := dd eh t with hδ
  have hδ0 : 0 ≤ δ := dd_nonneg h0 t
  have hδ1 : δ < 1 := dd_lt_one h0 h1 t
  have hmul := dd_mul (eh := eh) t ht
  have hb : 1 - eh ≤ (1 - δ) ^ (2 * m) := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) (2 * m)
    have h2 : (2 * m : ℝ) * δ ≤ 2 * t * δ := by
      have : (m:ℝ) ≤ t := by exact_mod_cast hm
      nlinarith
    calc 1 - eh = 1 + (2 * (t:ℝ)) * (-δ) := by rw [← hmul]; ring
      _ ≤ 1 + ((2 * m : ℕ):ℝ) * (-δ) := by push_cast; nlinarith
      _ ≤ _ := by
        have e : (1:ℝ) + -δ = 1 - δ := by ring
        rw [e] at this; exact this
  have h1m : 0 < (1 - δ) ^ m := pow_pos (by linarith) m
  have hc := dc_pos h0 h1
  have ha := da_pos h0
  -- a (1-δ)^(2m) > c
  have key : dc eh < da eh * (1 - δ) ^ (2 * m) := by
    have : da eh * (1 - eh) = (1 - eh ^ 2) / (2 * eh) := by unfold da; field_simp; ring
    have h3 : dc eh < da eh * (1 - eh) := by
      rw [this]; unfold dc; apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith
    calc dc eh < da eh * (1 - eh) := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hb ha.le
  have hprod : (1 + δ) ^ m * (1 - δ) ^ m ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have : dc eh * ((1 + δ) ^ m * (1 - δ) ^ m) ≤ dc eh := by
    calc _ ≤ dc eh * 1 := mul_le_mul_of_nonneg_left hprod hc.le
      _ = _ := by ring
  have h4 : dc eh * (1 + δ) ^ m * (1 - δ) ^ m < da eh * (1 - δ) ^ m * (1 - δ) ^ m := by
    calc dc eh * (1 + δ) ^ m * (1 - δ) ^ m = dc eh * ((1 + δ) ^ m * (1 - δ) ^ m) := by ring
      _ ≤ dc eh := this
      _ < da eh * (1 - δ) ^ (2 * m) := key
      _ = _ := by rw [pow_mul']; ring
  have := lt_of_mul_lt_mul_right h4 h1m.le
  linarith

/-- bounds on the closed forms -/
theorem AB_bounds {eh β : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (t : ℕ) (hβ : |β| ≤ 1)
    (xr : ℕ → ℝ) (hx : ∀ k, |xr k| ≤ 1) (n : ℕ) :
    da eh * (1 - dd eh t) ^ n ≤ Ac (β * dd eh t) (da eh) xr n ∧
    0 ≤ Bc (β * dd eh t) (dc eh) xr n ∧
    Bc (β * dd eh t) (dc eh) xr n ≤ dc eh * (1 + dd eh t) ^ n := by
  set δ := dd eh t
  have hδ0 : 0 ≤ δ := dd_nonneg h0 t
  have hδ1 : δ < 1 := dd_lt_one h0 h1 t
  have he : ∀ k, |β * δ * xr k| ≤ δ := by
    intro k
    rw [abs_mul, abs_mul, abs_of_nonneg hδ0]
    calc |β| * δ * |xr k| ≤ 1 * δ * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hβ hδ0) (hx k) (abs_nonneg _) (by positivity)
      _ = δ := by ring
  have hlo : ∀ k, 1 - δ ≤ 1 + β * δ * xr k := fun k => by have := (abs_le.1 (he k)).1; linarith
  have hhi : ∀ k, 1 + β * δ * xr k ≤ 1 + δ := fun k => by have := (abs_le.1 (he k)).2; linarith
  have hlo' : ∀ k, 1 - δ ≤ 1 - β * δ * xr k := fun k => by have := (abs_le.1 (he k)).2; linarith
  have hhi' : ∀ k, 1 - β * δ * xr k ≤ 1 + δ := fun k => by have := (abs_le.1 (he k)).1; linarith
  have ha := da_pos h0
  have hc := dc_pos h0 h1
  unfold Ac Bc
  refine ⟨?_, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ ha.le
    calc (1 - δ) ^ n = ∏ k ∈ range n, (1 - δ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun k _ => by linarith) (fun k _ => hlo k)
  · apply mul_nonneg hc.le
    exact Finset.prod_nonneg (fun k _ => by linarith [hlo' k])
  · apply mul_le_mul_of_nonneg_left _ hc.le
    calc ∏ k ∈ range n, (1 - β * δ * xr k) ≤ ∏ k ∈ range n, (1 + δ) :=
          Finset.prod_le_prod (fun k _ => by linarith [hlo' k]) (fun k _ => hhi' k)
      _ = _ := by simp

end E90

open MeasureTheory SoSPlantedCSP.Reduction

namespace E90

noncomputable def xfun (e A B u : ℝ) : ℝ :=
  if u * (2 * (A - B)) - (A * (1 + e) - B * (1 - e)) ≤ 0 then 1 else -1

noncomputable def ABs (e a c : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, c)
  | n + 1 =>
    if xfun e (ABs e a c ω n).1 (ABs e a c ω n).2 (ω n) = 1 then
      ((ABs e a c ω n).1 * (1 + e), (ABs e a c ω n).2 * (1 - e))
    else ((ABs e a c ω n).1 * (1 - e), (ABs e a c ω n).2 * (1 + e))

noncomputable def xv (e a c : ℝ) (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  xfun e (ABs e a c ω n).1 (ABs e a c ω n).2 (ω n)

theorem xfun_pm (e A B u : ℝ) : xfun e A B u = 1 ∨ xfun e A B u = -1 := by
  unfold xfun; split_ifs <;> simp

theorem xv_pm (e a c : ℝ) (ω : ℕ → ℝ) (n : ℕ) : xv e a c ω n = 1 ∨ xv e a c ω n = -1 :=
  xfun_pm _ _ _ _

theorem ABs_succ (e a c : ℝ) (ω : ℕ → ℝ) (n : ℕ) :
    ABs e a c ω (n + 1) = ((ABs e a c ω n).1 * (1 + e * xv e a c ω n),
      (ABs e a c ω n).2 * (1 - e * xv e a c ω n)) := by
  rw [ABs]
  have h := xv_pm e a c ω n
  unfold xv at h ⊢
  rcases h with h | h
  · rw [if_pos h, h]; simp
  · rw [if_neg (by rw [h]; norm_num), h]
    refine Prod.ext ?_ ?_ <;> simp only [mul_neg, mul_one, sub_neg_eq_add, ← sub_eq_add_neg]

theorem ABs_eq (e a c : ℝ) (ω xr : ℕ → ℝ) :
    ∀ n, (∀ j < n, xv e a c ω j = xr j) → ABs e a c ω n = (Ac e a xr n, Bc e c xr n) := by
  intro n
  induction n with
  | zero => intro _; simp [ABs, Ac, Bc]
  | succ n ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    rw [ABs_succ, h1, h n (by omega)]
    simp [Ac, Bc, Finset.prod_range_succ, mul_assoc]

noncomputable def Pk (e a c : ℝ) (xr : ℕ → ℝ) (n : ℕ) : ℝ :=
  Ac e a xr n * (1 + e) - Bc e c xr n * (1 - e)
noncomputable def Qk (e a c : ℝ) (xr : ℕ → ℝ) (n : ℕ) : ℝ :=
  Ac e a xr n * (1 - e) - Bc e c xr n * (1 + e)

theorem PQ_pos {eh β : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (t : ℕ) (hβ : |β| ≤ 1)
    (xr : ℕ → ℝ) (hx : ∀ k, |xr k| ≤ 1) (n : ℕ) (hn : n < t) :
    0 < Pk (β * dd eh t) (da eh) (dc eh) xr n ∧ 0 < Qk (β * dd eh t) (da eh) (dc eh) xr n := by
  have hb := AB_bounds h0 h1 t hβ xr hx n
  have hG := G_pos h0 h1 t (n + 1) hn
  set δ := dd eh t with hδ
  have hδ0 : 0 ≤ δ := dd_nonneg h0 t
  have hδ1 : δ < 1 := dd_lt_one h0 h1 t
  have he : |β * δ| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hδ0]
    calc |β| * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hβ hδ0
      _ = δ := by ring
  have e1 := (abs_le.1 he).1
  have e2 := (abs_le.1 he).2
  obtain ⟨hA, hB0, hB⟩ := hb
  have hpw : 0 ≤ da eh * (1 - δ) ^ n := mul_nonneg (da_pos h0).le (pow_nonneg (by linarith) _)
  have hpw2 : 0 ≤ Bc (β * δ) (dc eh) xr n := hB0
  unfold Pk Qk
  constructor
  · have i1 : da eh * (1 - δ) ^ n * (1 - δ) ≤ Ac (β * δ) (da eh) xr n * (1 + β * δ) :=
      mul_le_mul hA (by linarith) (by linarith) (le_trans hpw hA)
    have i2 : Bc (β * δ) (dc eh) xr n * (1 - β * δ) ≤ dc eh * (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul hB (by linarith) (by linarith) (le_trans hpw2 hB)
    have : da eh * (1 - δ) ^ (n + 1) - dc eh * (1 + δ) ^ (n + 1) =
      da eh * (1 - δ) ^ n * (1 - δ) - dc eh * (1 + δ) ^ n * (1 + δ) := by ring
    linarith
  · have i1 : da eh * (1 - δ) ^ n * (1 - δ) ≤ Ac (β * δ) (da eh) xr n * (1 - β * δ) :=
      mul_le_mul hA (by linarith) (by linarith) (le_trans hpw hA)
    have i2 : Bc (β * δ) (dc eh) xr n * (1 + β * δ) ≤ dc eh * (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul hB (by linarith) (by linarith) (le_trans hpw2 hB)
    have : da eh * (1 - δ) ^ (n + 1) - dc eh * (1 + δ) ^ (n + 1) =
      da eh * (1 - δ) ^ n * (1 - δ) - dc eh * (1 + δ) ^ n * (1 + δ) := by ring
    linarith

theorem xfun_iff (e A B u : ℝ) (hD : 0 < 2 * (A - B)) :
    xfun e A B u = 1 ↔ u ≤ (A * (1 + e) - B * (1 - e)) / (2 * (A - B)) := by
  unfold xfun
  rw [le_div_iff₀ hD]
  split_ifs with h
  · simp; linarith
  · simp only [show ¬((-1:ℝ) = 1) by norm_num, false_iff, not_le]; linarith [not_le.1 h]

theorem ev_iff (e a c : ℝ) (xr : ℕ → ℝ) (hxr : ∀ k, xr k = 1 ∨ xr k = -1) (t : ℕ)
    (hD : ∀ n < t, 0 < 2 * (Ac e a xr n - Bc e c xr n)) (ω : ℕ → ℝ) :
    (∀ k < t, xv e a c ω k = xr k) ↔
      ∀ k < t, (xr k = 1 ∧ ω k ≤ Pk e a c xr k / (2 * (Ac e a xr k - Bc e c xr k))) ∨
        (xr k = -1 ∧ Pk e a c xr k / (2 * (Ac e a xr k - Bc e c xr k)) < ω k) := by
  have key : ∀ k < t, (∀ j < k, xv e a c ω j = xr j) →
      (xv e a c ω k = 1 ↔ ω k ≤ Pk e a c xr k / (2 * (Ac e a xr k - Bc e c xr k))) := by
    intro k hk hj
    unfold xv
    rw [ABs_eq e a c ω xr k hj]
    exact xfun_iff _ _ _ _ (hD k hk)
  constructor
  · intro h k hk
    have hj : ∀ j < k, xv e a c ω j = xr j := fun j hj => h j (by omega)
    have := key k hk hj
    have hk' := h k hk
    rcases hxr k with h1 | h1
    · left; refine ⟨h1, ?_⟩; rw [← this, hk', h1]
    · right; refine ⟨h1, ?_⟩
      by_contra hc
      have := this.2 (not_lt.1 hc)
      rw [hk', h1] at this; norm_num at this
  · intro h k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have := key k hk (fun j hj => ih j hj (by omega))
      rcases h k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; exact this.2 h2
      · rw [h1]
        rcases xv_pm e a c ω k with h3 | h3
        · exact absurd (this.1 h3) (not_le.2 h2)
        · exact h3

end E90

namespace E90

open MeasureTheory SoSPlantedCSP.Reduction

theorem Ac_succ (e a : ℝ) (xr : ℕ → ℝ) (n : ℕ) :
    Ac e a xr (n + 1) = Ac e a xr n * (1 + e * xr n) := by
  simp [Ac, Finset.prod_range_succ, mul_assoc]
theorem Bc_succ (e c : ℝ) (xr : ℕ → ℝ) (n : ℕ) :
    Bc e c xr (n + 1) = Bc e c xr n * (1 - e * xr n) := by
  simp [Bc, Finset.prod_range_succ, mul_assoc]

theorem D_eq (e a c : ℝ) (xr : ℕ → ℝ) (n : ℕ) :
    2 * (Ac e a xr n - Bc e c xr n) = Pk e a c xr n + Qk e a c xr n := by
  unfold Pk Qk; ring

theorem telescope (e a c : ℝ) (xr : ℕ → ℝ) (hxr : ∀ k, xr k = 1 ∨ xr k = -1) (t : ℕ)
    (hP : ∀ n < t, 0 < Pk e a c xr n) (hQ : ∀ n < t, 0 < Qk e a c xr n) (h0 : a - c = 1) :
    ∀ n ≤ t, ∏ k ∈ Finset.range n,
      (if xr k = 1 then Pk e a c xr k / (2 * (Ac e a xr k - Bc e c xr k))
        else 1 - Pk e a c xr k / (2 * (Ac e a xr k - Bc e c xr k))) =
      (Ac e a xr n - Bc e c xr n) / 2 ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [Ac, Bc, h0]
  | succ n ih =>
    intro hn
    rw [Finset.prod_range_succ, ih (by omega)]
    have hD : 0 < 2 * (Ac e a xr n - Bc e c xr n) := by
      rw [D_eq]; have := hP n (by omega); have := hQ n (by omega); linarith
    have hD' : (Ac e a xr n - Bc e c xr n) ≠ 0 := by intro h; rw [h] at hD; simp at hD
    rw [Ac_succ, Bc_succ]
    rcases hxr n with h | h
    · rw [if_pos h, h]
      unfold Pk; field_simp; ring
    · rw [if_neg (by rw [h]; norm_num), h]
      have := D_eq e a c xr n
      unfold Pk Qk at *; field_simp; ring

theorem box_prob (e a c : ℝ) (xr : ℕ → ℝ) (hxr : ∀ k, xr k = 1 ∨ xr k = -1) (t : ℕ)
    (hP : ∀ n < t, 0 < Pk e a c xr n) (hQ : ∀ n < t, 0 < Qk e a c xr n) (h0 : a - c = 1) :
    MeasurableSet {ω : Tape | ∀ k < t, xv e a c (fun j => ((ω j : unitInterval) : ℝ)) k = xr k} ∧
    (tapeLaw {ω : Tape | ∀ k < t, xv e a c (fun j => ((ω j : unitInterval) : ℝ)) k = xr k}).toReal
      = (Ac e a xr t - Bc e c xr t) / 2 ^ t := by
  have hD : ∀ n < t, 0 < 2 * (Ac e a xr n - Bc e c xr n) := by
    intro n hn; rw [D_eq]; have := hP n hn; have := hQ n hn; linarith
  set p : ℕ → ℝ := fun k => Pk e a c xr k / (2 * (Ac e a xr k - Bc e c xr k)) with hp
  have hp01 : ∀ k < t, 0 < p k ∧ p k < 1 := by
    intro k hk
    have h1 := hP k hk; have h2 := hQ k hk
    have hDk := hD k hk
    constructor
    · exact div_pos h1 hDk
    · rw [hp]; simp only; rw [div_lt_one hDk, D_eq]; linarith
  let S : ℕ → Set unitInterval := fun k =>
    if xr k = 1 then {u | (u : ℝ) ≤ p k} else {u | p k < (u : ℝ)}
  have hset : {ω : Tape | ∀ k < t, xv e a c (fun j => ((ω j : unitInterval) : ℝ)) k = xr k}
      = Set.pi (↑(Finset.range t)) S := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    rw [ev_iff e a c xr hxr t hD]
    apply forall_congr'; intro k; apply imp_congr_right; intro hk
    simp only [S]
    rcases hxr k with h | h
    · rw [h]; simp only [hp]; norm_num
    · rw [h, if_neg (by norm_num)]; simp only [hp]; norm_num
  have hmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    simp only [S]
    split_ifs
    · exact measurableSet_le measurable_subtype_coe measurable_const
    · exact measurableSet_lt measurable_const measurable_subtype_coe
  have hvol : ∀ k < t, volume (S k) = ENNReal.ofReal
      (if xr k = 1 then p k else 1 - p k) := by
    intro k hk
    obtain ⟨hp0, hp1⟩ := hp01 k hk
    simp only [S]
    split_ifs with h
    · have : {u : unitInterval | (u : ℝ) ≤ p k} = Set.Iic ⟨p k, hp0.le, hp1.le⟩ := by
        ext u; simp [Subtype.coe_le_coe.symm]
      rw [this, unitInterval.volume_Iic]
    · have : {u : unitInterval | p k < (u : ℝ)} = Set.Ioi ⟨p k, hp0.le, hp1.le⟩ := by
        ext u; simp [Subtype.coe_lt_coe.symm]
      rw [this, unitInterval.volume_Ioi]
  rw [hset]
  refine ⟨MeasurableSet.pi (Finset.countable_toSet _) (fun k _ => hmeas k), ?_⟩
  unfold tapeLaw
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => (volume : Measure unitInterval)) (fun i _ => hmeas i)]
  rw [ENNReal.toReal_prod]
  have : ∀ k ∈ Finset.range t, (volume (S k)).toReal =
      (if xr k = 1 then p k else 1 - p k) := by
    intro k hk
    rw [hvol k (Finset.mem_range.1 hk), ENNReal.toReal_ofReal]
    obtain ⟨hp0, hp1⟩ := hp01 k (Finset.mem_range.1 hk)
    split_ifs <;> linarith
  rw [Finset.prod_congr rfl this]
  exact telescope e a c xr hxr t hP hQ h0 t le_rfl

end E90

namespace E90

open SoSPlantedCSP.Reduction SmaleNinth

noncomputable def prog : Program := [
  .core (.load 0 0), .core (.pinc 0), .core (.load 1 0), .core (.pinc 0), .core (.load 2 0),
  .core (.pset 0 (-1)), .core (.const 3 1), .core (.const 4 2), .core (.const 14 (-1)),
  .core (.const 15 0), .core (.mul 6 4 1), .core (.add 7 3 1), .core (.div 8 7 6),
  .core (.sub 7 3 1), .core (.div 9 7 6), .core (.mul 7 4 2), .core (.div 10 1 7),
  .core (.mul 10 0 10), .core (.add 16 3 10), .core (.sub 17 3 10),
  -- 20
  .core (.jle 2 41), .core (.mul 11 8 16), .core (.mul 7 9 17), .core (.sub 11 11 7),
  .core (.sub 12 8 9), .core (.mul 12 4 12), .unif 13, .core (.mul 13 13 12),
  .core (.sub 13 13 11), .core (.jle 13 34),
  -- 30
  .core (.store 0 14), .core (.mul 8 8 17), .core (.mul 9 9 16), .core (.jle 15 38),
  .core (.store 0 3), .core (.mul 8 8 16), .core (.mul 9 9 17), .core (.jle 15 38),
  -- 38
  .core (.pdec 0), .core (.sub 2 2 3), .core (.jle 15 20), .core .accept]


def Inv (β eh : ℝ) (t : ℕ) (ω : ℕ → ℝ) (k : ℕ) (s : State) : Prop :=
  s.cursor = k ∧ s.cfg.pc = 20 ∧ s.cfg.regs 0 = β ∧ s.cfg.regs 1 = eh ∧
  s.cfg.regs 2 = (t : ℝ) - k ∧ s.cfg.regs 3 = 1 ∧ s.cfg.regs 4 = 2 ∧
  s.cfg.regs 8 = (ABs (β * dd eh t) (da eh) (dc eh) ω k).1 ∧
  s.cfg.regs 9 = (ABs (β * dd eh t) (da eh) (dc eh) ω k).2 ∧
  s.cfg.regs 10 = β * dd eh t ∧ s.cfg.regs 14 = -1 ∧ s.cfg.regs 15 = 0 ∧
  s.cfg.regs 16 = 1 + β * dd eh t ∧ s.cfg.regs 17 = 1 - β * dd eh t ∧
  s.cfg.ptrs 0 = -1 - (k : ℤ) ∧
  ∀ j < k, s.cfg.mem (-1 - (j : ℤ)) = xv (β * dd eh t) (da eh) (dc eh) ω j

theorem init_inv (b : ℤˣ) (eh : ℝ) (t : ℕ) (ω : Tape) :
    Inv ((b : ℤ) : ℝ) eh t (fun j => ((ω j : unitInterval) : ℝ)) 0
      (run prog (encSplit b eh t) ω 20) := by
  unfold Inv
  simp [run, Function.iterate_succ_apply', step, coreProgram, SmaleNinth.RAMStep, prog, initState,
    encSplit, listMem, ABs, da, dc, dd]



theorem iter_plus (ω : Tape) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (cur : ℕ)
    (h : ¬ regs 2 ≤ 0) (h15 : regs 15 ≤ 0)
    (hc : (ω cur : ℝ) * (regs 4 * (regs 8 - regs 9)) ≤ regs 8 * regs 16 - regs 9 * regs 17) :
    let s' := (step prog ω)^[17] ⟨⟨20, regs, ptrs, mem⟩, cur⟩
    s'.cursor = cur + 1 ∧ s'.cfg.pc = 20 ∧ s'.cfg.regs 0 = regs 0 ∧ s'.cfg.regs 1 = regs 1 ∧
    s'.cfg.regs 2 = regs 2 - regs 3 ∧ s'.cfg.regs 3 = regs 3 ∧ s'.cfg.regs 4 = regs 4 ∧
    s'.cfg.regs 8 = regs 8 * regs 16 ∧ s'.cfg.regs 9 = regs 9 * regs 17 ∧
    s'.cfg.regs 10 = regs 10 ∧ s'.cfg.regs 14 = regs 14 ∧ s'.cfg.regs 15 = regs 15 ∧
    s'.cfg.regs 16 = regs 16 ∧ s'.cfg.regs 17 = regs 17 ∧ s'.cfg.ptrs 0 = ptrs 0 - 1 ∧
    s'.cfg.mem = Function.update mem (ptrs 0) (regs 3) := by
  simp [Function.iterate_succ_apply', step, coreProgram, SmaleNinth.RAMStep, prog, h, h15, hc]

theorem iter_minus (ω : Tape) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (cur : ℕ)
    (h : ¬ regs 2 ≤ 0) (h15 : regs 15 ≤ 0)
    (hc : ¬ ((ω cur : ℝ) * (regs 4 * (regs 8 - regs 9)) ≤ regs 8 * regs 16 - regs 9 * regs 17)) :
    let s' := (step prog ω)^[17] ⟨⟨20, regs, ptrs, mem⟩, cur⟩
    s'.cursor = cur + 1 ∧ s'.cfg.pc = 20 ∧ s'.cfg.regs 0 = regs 0 ∧ s'.cfg.regs 1 = regs 1 ∧
    s'.cfg.regs 2 = regs 2 - regs 3 ∧ s'.cfg.regs 3 = regs 3 ∧ s'.cfg.regs 4 = regs 4 ∧
    s'.cfg.regs 8 = regs 8 * regs 17 ∧ s'.cfg.regs 9 = regs 9 * regs 16 ∧
    s'.cfg.regs 10 = regs 10 ∧ s'.cfg.regs 14 = regs 14 ∧ s'.cfg.regs 15 = regs 15 ∧
    s'.cfg.regs 16 = regs 16 ∧ s'.cfg.regs 17 = regs 17 ∧ s'.cfg.ptrs 0 = ptrs 0 - 1 ∧
    s'.cfg.mem = Function.update mem (ptrs 0) (regs 14) := by
  simp [Function.iterate_succ_apply', step, coreProgram, SmaleNinth.RAMStep, prog, h, h15, hc]

theorem iter_inv (b : ℤˣ) (eh : ℝ) (t : ℕ) (ω : Tape) (k : ℕ) (s : State)
    (h : Inv ((b : ℤ) : ℝ) eh t (fun j => ((ω j : unitInterval) : ℝ)) k s) (hk : k < t) :
    Inv ((b : ℤ) : ℝ) eh t (fun j => ((ω j : unitInterval) : ℝ)) (k + 1)
      ((step prog ω)^[17] s) := by
  obtain ⟨cfg, cur⟩ := s
  obtain ⟨pc, regs, ptrs, mem⟩ := cfg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst h1 h2
  have hpos : ¬ (regs 2 ≤ 0) := by
    rw [h5]; have : (cur:ℝ) < t := by exact_mod_cast hk
    linarith
  have h12' : regs 15 ≤ 0 := by rw [h12]
  set β : ℝ := ((b : ℤ) : ℝ) with hβ
  set e := β * dd eh t with he
  have hxv : xv e (da eh) (dc eh) (fun j => ((ω j : unitInterval) : ℝ)) cur =
      xfun e (regs 8) (regs 9) (ω cur : ℝ) := by
    unfold xv; rw [h8, h9]
  have hABs : ABs e (da eh) (dc eh) (fun j => ((ω j : unitInterval) : ℝ)) (cur + 1) =
      if xfun e (regs 8) (regs 9) (ω cur : ℝ) = 1 then (regs 8 * (1 + e), regs 9 * (1 - e))
      else (regs 8 * (1 - e), regs 9 * (1 + e)) := by
    rw [ABs]; simp only [h8, h9]
  have hcond : xfun e (regs 8) (regs 9) (ω cur : ℝ) = 1 ↔
      (ω cur : ℝ) * (regs 4 * (regs 8 - regs 9)) ≤ regs 8 * regs 16 - regs 9 * regs 17 := by
    unfold xfun
    rw [h7, h13, h14]
    split_ifs with hh
    · simp only [true_iff]; linarith
    · simp only [show ¬((-1:ℝ) = 1) by norm_num, false_iff, not_le]; linarith [not_le.1 hh]
  by_cases hc : (ω cur : ℝ) * (regs 4 * (regs 8 - regs 9)) ≤ regs 8 * regs 16 - regs 9 * regs 17
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ :=
      iter_plus ω regs ptrs mem cur hpos h12' hc
    have hx1 : xfun e (regs 8) (regs 9) (ω cur : ℝ) = 1 := hcond.2 hc
    refine ⟨g1, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g3, h3]
    · rw [g4, h4]
    · rw [g5, h5, h6]; push_cast; ring
    · rw [g6, h6]
    · rw [g7, h7]
    · rw [g8, hABs, if_pos hx1, h13]
    · rw [g9, hABs, if_pos hx1, h14]
    · rw [g10, h10]
    · rw [g11, h11]
    · rw [g12, h12]
    · rw [g13, h13]
    · rw [g14, h14]
    · rw [g15, h15]; push_cast; ring
    · intro j hj
      rw [g16]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [Function.update_of_ne, h16 j hj]
        rw [h15]; intro hh; have : (j:ℤ) = cur := by linarith
        have : j = cur := by exact_mod_cast this
        omega
      · subst hj
        rw [h15, show (-1 - (j:ℤ)) = -1 - (j:ℤ) from rfl, Function.update_self, h6, hxv, hx1]
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ :=
      iter_minus ω regs ptrs mem cur hpos h12' hc
    have hx1 : xfun e (regs 8) (regs 9) (ω cur : ℝ) = -1 := by
      rcases xfun_pm e (regs 8) (regs 9) (ω cur : ℝ) with h | h
      · exact absurd (hcond.1 h) hc
      · exact h
    have hx2 : ¬ (xfun e (regs 8) (regs 9) (ω cur : ℝ) = 1) := by rw [hx1]; norm_num
    refine ⟨g1, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g3, h3]
    · rw [g4, h4]
    · rw [g5, h5, h6]; push_cast; ring
    · rw [g6, h6]
    · rw [g7, h7]
    · rw [g8, hABs, if_neg hx2, h14]
    · rw [g9, hABs, if_neg hx2, h13]
    · rw [g10, h10]
    · rw [g11, h11]
    · rw [g12, h12]
    · rw [g13, h13]
    · rw [g14, h14]
    · rw [g15, h15]; push_cast; ring
    · intro j hj
      rw [g16]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [Function.update_of_ne, h16 j hj]
        rw [h15]; intro hh; have : (j:ℤ) = cur := by linarith
        have : j = cur := by exact_mod_cast this
        omega
      · subst hj
        rw [h15, Function.update_self, h11, hxv, hx1]


theorem run_inv (b : ℤˣ) (eh : ℝ) (t : ℕ) (ω : Tape) :
    ∀ k ≤ t, Inv ((b : ℤ) : ℝ) eh t (fun j => ((ω j : unitInterval) : ℝ)) k
      (run prog (encSplit b eh t) ω (20 + 17 * k)) := by
  intro k
  induction k with
  | zero => intro _; exact init_inv b eh t ω
  | succ k ih =>
    intro hk
    have := iter_inv b eh t ω k _ (ih (by omega)) (by omega)
    have e : run prog (encSplit b eh t) ω (20 + 17 * (k + 1)) =
        (step prog ω)^[17] (run prog (encSplit b eh t) ω (20 + 17 * k)) := by
      unfold run
      rw [← Function.iterate_add_apply]
      congr 1; ring
    rw [e]; exact this

theorem halted_step (P : Program) (ω : Tape) (s : State) (h : Halted P s) : step P ω s = s := by
  unfold Halted at h
  unfold step
  rcases h with h | h | h
  · rw [h]
  · rw [h]; simp [coreProgram, SmaleNinth.RAMStep, h]
  · rw [h]; simp [coreProgram, SmaleNinth.RAMStep, h]

theorem halted_run (P : Program) (x : ℤ → ℝ) (ω : Tape) (m : ℕ) (h : Halted P (run P x ω m)) :
    ∀ d, run P x ω (m + d) = run P x ω m := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have : run P x ω (m + (d + 1)) = step P ω (run P x ω (m + d)) := by
      unfold run; rw [← add_assoc, Function.iterate_succ_apply']
    rw [this, ih, halted_step P ω _ h]

theorem finalMem_eq (P : Program) (x : ℤ → ℝ) (ω : Tape) (T : ℕ) (h : Halted P (run P x ω T)) :
    finalMem P x ω = (run P x ω T).cfg.mem := by
  classical
  have hex : ∃ t, Halted P (run P x ω t) := ⟨T, h⟩
  unfold finalMem
  rw [dif_pos hex]
  have hm := Nat.find_spec hex
  have hle : Nat.find hex ≤ T := Nat.find_min' hex h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, halted_run P x ω _ hm d]

theorem final_state (b : ℤˣ) (eh : ℝ) (t : ℕ) (ω : Tape) :
    Halted prog (run prog (encSplit b eh t) ω (20 + 17 * t + 1)) ∧
    ∀ j < t, (run prog (encSplit b eh t) ω (20 + 17 * t + 1)).cfg.mem (-1 - (j : ℤ)) =
      xv (((b : ℤ) : ℝ) * dd eh t) (da eh) (dc eh) (fun j => ((ω j : unitInterval) : ℝ)) j := by
  have hI := run_inv b eh t ω t le_rfl
  have e : run prog (encSplit b eh t) ω (20 + 17 * t + 1) =
      step prog ω (run prog (encSplit b eh t) ω (20 + 17 * t)) := by
    unfold run; rw [Function.iterate_succ_apply']
  rw [e]
  generalize run prog (encSplit b eh t) ω (20 + 17 * t) = s at hI
  obtain ⟨cfg, cur⟩ := s
  obtain ⟨pc, regs, ptrs, mem⟩ := cfg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hI
  simp only at h1 h2 h5 h16
  subst h2
  have : regs 2 ≤ 0 := by rw [h5]; simp
  constructor
  · simp [Halted, step, coreProgram, SmaleNinth.RAMStep, prog, this]
  · intro j hj
    simp [step, coreProgram, SmaleNinth.RAMStep, prog, this]
    exact h16 j hj

end E90

namespace E90

open SoSPlantedCSP.Reduction

theorem sum_units (f : ℤˣ → ℝ) : ∑ y, f y = f 1 + f (-1) := by
  have : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or]
  rw [this, Finset.sum_pair (by decide)]

noncomputable def Fp (eh : ℝ) (t : ℕ) (σ : ℝ) (x : Fin t → ℤˣ) : ℝ :=
  ∏ i, (1 + ((x i : ℤ) : ℝ) * (σ * dd eh t)) / 2

noncomputable def Kf (eh : ℝ) (t : ℕ) (β : ℝ) (x : Fin t → ℤˣ) : ℝ :=
  da eh * Fp eh t β x - dc eh * Fp eh t (-β) x

theorem Fp_nonneg {eh : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (t : ℕ) {σ : ℝ} (hσ : |σ| ≤ 1)
    (x : Fin t → ℤˣ) : 0 ≤ Fp eh t σ x := by
  apply Finset.prod_nonneg; intro i _
  have hδ0 := dd_nonneg h0 t
  have hδ1 := dd_lt_one h0 h1 t
  have : |((x i : ℤ) : ℝ) * (σ * dd eh t)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hδ0]
    have : |((x i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (x i) with h | h <;> simp [h]
    rw [this]; nlinarith [abs_nonneg σ]
  have := (abs_le.1 this).1
  linarith

theorem mix_eq {eh : ℝ} (h0 : 0 < eh) (ε : ℝ) (t : ℕ) (s : ℤˣ) (x : Fin t → ℤˣ) :
    ∑ r : ℤˣ, biasMass ε r * Kf eh t (((s * r : ℤˣ) : ℤ) : ℝ) x =
      Fp eh t ((s : ℤ) : ℝ) x + ((1 - ε / eh) / 2) *
        (Fp eh t (-((s : ℤ) : ℝ)) x - Fp eh t ((s : ℤ) : ℝ) x) := by
  have hac : da eh - dc eh = 1 := da_sub_dc h0
  have hac2 : da eh + dc eh = 1 / eh := by unfold da dc; field_simp; ring
  have hda : da eh = dc eh + 1 := by linarith
  have hinv : ε / eh = ε * (2 * dc eh + 1) := by
    rw [div_eq_mul_one_div, show 1 / eh = 2 * dc eh + 1 by rw [← hac2]; linarith]
  rw [sum_units]
  unfold biasMass Kf
  rw [hinv, hda]
  rcases Int.units_eq_one_or s with h | h <;> subst h <;> simp <;> ring


theorem sum_p (c : ℝ) : ∑ y : ℤˣ, (1 + ((y : ℤ) : ℝ) * c) / 2 = 1 := by
  rw [sum_units]; simp; ring

theorem sum_p_abs (c c' : ℝ) :
    ∑ y : ℤˣ, |(1 + ((y : ℤ) : ℝ) * c) / 2 - (1 + ((y : ℤ) : ℝ) * c') / 2| = |c - c'| := by
  rw [sum_units]; simp
  have h1 : |(1 + c) / 2 - (1 + c') / 2| = |c - c'| / 2 := by
    rw [show (1 + c) / 2 - (1 + c') / 2 = (c - c') / 2 by ring, abs_div]; norm_num
  have h2 : |(1 - c) / 2 - (1 - c') / 2| = |c - c'| / 2 := by
    rw [show (1 - c) / 2 - (1 - c') / 2 = -(c - c') / 2 by ring, abs_div, abs_neg]; norm_num
  have h3 : |(1 + -c) / 2 - (1 + -c') / 2| = |c - c'| / 2 := by
    rw [show (1 + -c) / 2 - (1 + -c') / 2 = -(c - c') / 2 by ring, abs_div, abs_neg]; norm_num
  simp only [h1, h3]; ring

theorem prod_l1 (t : ℕ) (c c' : Fin t → ℝ) (hc : ∀ i, |c i| ≤ 1) (hc' : ∀ i, |c' i| ≤ 1) :
    ∑ x : Fin t → ℤˣ, |∏ i, (1 + ((x i : ℤ) : ℝ) * c i) / 2 - ∏ i, (1 + ((x i : ℤ) : ℝ) * c' i) / 2|
      ≤ ∑ i, |c i - c' i| := by
  have nn : ∀ (d : ℝ), |d| ≤ 1 → ∀ y : ℤˣ, 0 ≤ (1 + ((y : ℤ) : ℝ) * d) / 2 := by
    intro d hd y
    have : |((y : ℤ) : ℝ) * d| ≤ 1 := by
      rw [abs_mul]
      have : |((y : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or y with h | h <;> simp [h]
      rw [this]; linarith
    have := (abs_le.1 this).1; linarith
  have := l1_prod (α := ℤˣ) t (fun i (y : ℤˣ) => (1 + ((y : ℤ) : ℝ) * c i) / 2)
    (fun i (y : ℤˣ) => (1 + ((y : ℤ) : ℝ) * c' i) / 2) (fun i => nn _ (hc i)) (fun i => nn _ (hc' i))
    (fun i => sum_p _) (fun i => sum_p _)
  simpa only [sum_p_abs] using this


theorem final_ineq {eh : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℕ) (s : ℤˣ) (A : Finset (Fin t → ℤˣ)) :
    ∑ x ∈ A, ∑ r : ℤˣ, biasMass ε r * Kf eh t (((s * r : ℤˣ) : ℤ) : ℝ) x ≤
      ∑ x ∈ A, iidMass (biasMass (((s : ℤ) : ℝ) * ε / (2 * (t : ℝ)))) x + |eh - ε| := by
  have hs : |((s : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
  set sS : ℝ := ((s : ℤ) : ℝ) with hsS
  set δ := dd eh t with hδ
  have hδ0 : 0 ≤ δ := dd_nonneg h0 t
  have hδ1 : δ < 1 := dd_lt_one h0 h1 t
  have hT1 : (t : ℝ) * δ ≤ eh / 2 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp; linarith
    · have := dd_mul (eh := eh) t ht; linarith
  have hT2 : (t : ℝ) * |sS * δ - sS * ε / (2 * t)| ≤ |eh - ε| / 2 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp; positivity
    · have htp : (0 : ℝ) < t := by exact_mod_cast ht
      have : sS * δ - sS * ε / (2 * t) = sS * (eh - ε) / (2 * t) := by
        rw [hδ]; unfold dd; field_simp
      rw [this, abs_div, abs_mul, hs, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
      field_simp; simp
  have hc1 : |sS * δ| ≤ 1 := by rw [abs_mul, hs, abs_of_nonneg hδ0]; linarith
  have hc2 : |-sS * δ| ≤ 1 := by rw [abs_mul, abs_neg, hs, abs_of_nonneg hδ0]; linarith
  have hc3 : |sS * ε / (2 * t)| ≤ 1 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have htp : (1 : ℝ) ≤ t := by exact_mod_cast ht
      rw [abs_div, abs_mul, hs, abs_of_nonneg hε0, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
      rw [div_le_one (by positivity)]; linarith
  -- L1 bounds
  have L1a : ∑ x : Fin t → ℤˣ, |Fp eh t sS x - iidMass (biasMass (sS * ε / (2 * (t : ℝ)))) x| ≤
      (t : ℝ) * |sS * δ - sS * ε / (2 * t)| := by
    have := prod_l1 t (fun _ => sS * δ) (fun _ => sS * ε / (2 * t)) (fun _ => hc1) (fun _ => hc3)
    simpa [Fp, iidMass, biasMass] using this
  have L1b : ∑ x : Fin t → ℤˣ, |Fp eh t (-sS) x - Fp eh t sS x| ≤ (t : ℝ) * |-sS * δ - sS * δ| := by
    have := prod_l1 t (fun _ => -sS * δ) (fun _ => sS * δ) (fun _ => hc2) (fun _ => hc1)
    simpa [Fp] using this
  have hmu : |(1 - ε / eh) / 2| * (t * |-sS * δ - sS * δ|) ≤ |eh - ε| / 2 := by
    have : |-sS * δ - sS * δ| = 2 * δ := by
      rw [show -sS * δ - sS * δ = -(2 * (sS * δ)) by ring, abs_neg, abs_mul, abs_mul, hs,
        abs_of_nonneg hδ0]; norm_num
    rw [this]
    have h2 : |(1 - ε / eh) / 2| = |eh - ε| / (2 * eh) := by
      rw [show (1 - ε / eh) / 2 = (eh - ε) / (2 * eh) by field_simp, abs_div,
        abs_of_pos (by positivity : (0:ℝ) < 2 * eh)]
    rw [h2]
    calc |eh - ε| / (2 * eh) * (t * (2 * δ)) = |eh - ε| / (2 * eh) * (2 * (t * δ)) := by ring
      _ ≤ |eh - ε| / (2 * eh) * (2 * (eh / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = |eh - ε| / 2 := by field_simp
  simp only [mix_eq h0]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e1 : ∑ x ∈ A, Fp eh t sS x ≤ ∑ x ∈ A, iidMass (biasMass (sS * ε / (2 * (t : ℝ)))) x +
      ∑ x : Fin t → ℤˣ, |Fp eh t sS x - iidMass (biasMass (sS * ε / (2 * (t : ℝ)))) x| := by
    have : ∑ x ∈ A, (Fp eh t sS x - iidMass (biasMass (sS * ε / (2 * (t : ℝ)))) x) ≤
        ∑ x : Fin t → ℤˣ, |Fp eh t sS x - iidMass (biasMass (sS * ε / (2 * (t : ℝ)))) x| :=
      calc _ ≤ ∑ x ∈ A, |Fp eh t sS x - iidMass (biasMass (sS * ε / (2 * (t : ℝ)))) x| :=
            Finset.sum_le_sum fun x _ => le_abs_self _
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_sub_distrib] at this; linarith
  have e2 : ((1 - ε / eh) / 2) * ∑ x ∈ A, (Fp eh t (-sS) x - Fp eh t sS x) ≤
      |(1 - ε / eh) / 2| * ∑ x : Fin t → ℤˣ, |Fp eh t (-sS) x - Fp eh t sS x| := by
    calc _ ≤ |(1 - ε / eh) / 2| * |∑ x ∈ A, (Fp eh t (-sS) x - Fp eh t sS x)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |(1 - ε / eh) / 2| * ∑ x ∈ A, |Fp eh t (-sS) x - Fp eh t sS x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)) (abs_nonneg _)
  have e3 : |(1 - ε / eh) / 2| * ∑ x : Fin t → ℤˣ, |Fp eh t (-sS) x - Fp eh t sS x| ≤
      |(1 - ε / eh) / 2| * (t * |-sS * δ - sS * δ|) :=
    mul_le_mul_of_nonneg_left L1b (abs_nonneg _)
  linarith

end E90

namespace E90

open SoSPlantedCSP.Reduction MeasureTheory

theorem Kf_eq {eh : ℝ} (β : ℝ) (t : ℕ) (x : Fin t → ℤˣ) :
    (Ac (β * dd eh t) (da eh) (fun k => if h : k < t then (((x ⟨k, h⟩ : ℤˣ) : ℤ) : ℝ) else 1) t -
      Bc (β * dd eh t) (dc eh) (fun k => if h : k < t then (((x ⟨k, h⟩ : ℤˣ) : ℤ) : ℝ) else 1) t) /
      2 ^ t = Kf eh t β x := by
  unfold Ac Bc Kf Fp
  rw [← Fin.prod_univ_eq_prod_range (fun k => 1 + β * dd eh t *
      (if h : k < t then (((x ⟨k, h⟩ : ℤˣ) : ℤ) : ℝ) else 1)) t,
    ← Fin.prod_univ_eq_prod_range (fun k => 1 - β * dd eh t *
      (if h : k < t then (((x ⟨k, h⟩ : ℤˣ) : ℤ) : ℝ) else 1)) t]
  simp only [Fin.is_lt, dif_pos, Fin.eta, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have e1 : ∏ i : Fin t, (1 + ((x i : ℤ) : ℝ) * (β * dd eh t)) =
      ∏ i : Fin t, (1 + β * dd eh t * ((x i : ℤ) : ℝ)) :=
    Finset.prod_congr rfl fun i _ => by ring
  have e2 : ∏ i : Fin t, (1 + ((x i : ℤ) : ℝ) * (-β * dd eh t)) =
      ∏ i : Fin t, (1 - β * dd eh t * ((x i : ℤ) : ℝ)) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [e1, e2]; ring


noncomputable def xrOf (t : ℕ) (x : Fin t → ℤˣ) : ℕ → ℝ :=
  fun k => if h : k < t then (((x ⟨k, h⟩ : ℤˣ) : ℤ) : ℝ) else 1

theorem xrOf_pm (t : ℕ) (x : Fin t → ℤˣ) (k : ℕ) : xrOf t x k = 1 ∨ xrOf t x k = -1 := by
  unfold xrOf
  split_ifs
  · rcases Int.units_eq_one_or (x ⟨k, ‹_›⟩) with h | h <;> simp [h]
  · simp

theorem split_iff (b : ℤˣ) (eh : ℝ) (t : ℕ) (ω : Tape) (x : Fin t → ℤˣ) :
    splitOut t (finalMem prog (encSplit b eh t) ω) = x ↔
      ∀ k < t, xv (((b : ℤ) : ℝ) * dd eh t) (da eh) (dc eh)
        (fun j => ((ω j : unitInterval) : ℝ)) k = xrOf t x k := by
  obtain ⟨hh, hm⟩ := final_state b eh t ω
  rw [finalMem_eq prog _ ω _ hh]
  have key : ∀ i : Fin t, splitOut t (run prog (encSplit b eh t) ω (20 + 17 * t + 1)).cfg.mem i =
      signOut (xv (((b : ℤ) : ℝ) * dd eh t) (da eh) (dc eh)
        (fun j => ((ω j : unitInterval) : ℝ)) i) := by
    intro i
    unfold splitOut
    rw [← hm i i.2]
    congr 2; push_cast; ring
  constructor
  · intro h k hk
    have := congrFun h ⟨k, hk⟩
    rw [key] at this
    unfold xrOf; rw [dif_pos hk]
    rcases xv_pm (((b : ℤ) : ℝ) * dd eh t) (da eh) (dc eh)
        (fun j => ((ω j : unitInterval) : ℝ)) k with h1 | h1
    · rw [h1] at this ⊢
      rcases Int.units_eq_one_or (x ⟨k, hk⟩) with h2 | h2 <;> rw [h2] at this <;>
        simp [signOut, h2] at this ⊢
    · rw [h1] at this ⊢
      rcases Int.units_eq_one_or (x ⟨k, hk⟩) with h2 | h2 <;> rw [h2] at this <;>
        simp [signOut, h2] at this ⊢
  · intro h
    funext i
    rw [key]
    have := h i i.2
    unfold xrOf at this; rw [dif_pos i.2] at this
    rw [this]
    rcases Int.units_eq_one_or (x i) with h1 | h1 <;> simp [h1, signOut]

theorem split_prob (b : ℤˣ) {eh : ℝ} (h0 : 0 < eh) (h1 : eh < 1) (t : ℕ)
    (A : Finset (Fin t → ℤˣ)) :
    (tapeLaw {ω : Tape | splitOut t (finalMem prog (encSplit b eh t) ω) ∈ A}).toReal =
      ∑ x ∈ A, Kf eh t ((b : ℤ) : ℝ) x := by
  classical
  have hβ : |((b : ℤ) : ℝ)| ≤ 1 := by rcases Int.units_eq_one_or b with h | h <;> simp [h]
  set box : (Fin t → ℤˣ) → Set Tape := fun x =>
    {ω : Tape | ∀ k < t, xv (((b : ℤ) : ℝ) * dd eh t) (da eh) (dc eh)
        (fun j => ((ω j : unitInterval) : ℝ)) k = xrOf t x k} with hbox
  have hset : {ω : Tape | splitOut t (finalMem prog (encSplit b eh t) ω) ∈ A} =
      ⋃ x ∈ A, box x := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, hbox]
    constructor
    · intro h; exact ⟨_, h, (split_iff b eh t ω _).1 rfl⟩
    · rintro ⟨x, hx, h⟩; rw [(split_iff b eh t ω x).2 h]; exact hx
  have hbm : ∀ x, MeasurableSet (box x) ∧ (tapeLaw (box x)).toReal = Kf eh t ((b : ℤ) : ℝ) x := by
    intro x
    have hx : ∀ k, |xrOf t x k| ≤ 1 := by
      intro k; rcases xrOf_pm t x k with h | h <;> rw [h] <;> simp
    have hPQ := fun n (hn : n < t) =>
      PQ_pos h0 h1 t hβ (xrOf t x) hx n hn
    obtain ⟨hm, hp⟩ := box_prob (((b : ℤ) : ℝ) * dd eh t) (da eh) (dc eh) (xrOf t x)
      (xrOf_pm t x) t (fun n hn => (hPQ n hn).1) (fun n hn => (hPQ n hn).2) (da_sub_dc h0)
    refine ⟨hm, ?_⟩
    rw [hp]; exact Kf_eq _ t x
  rw [hset]
  rw [measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun x _ => (hbm x).2
    · intro x _; exact measure_ne_top _ _
  · intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_left]
    intro ω hx hy
    apply hxy
    have h1 := (split_iff b eh t ω x).2 hx
    have h2 := (split_iff b eh t ω y).2 hy
    rw [← h1, h2]
  · intro x _; exact (hbm x).1

end E90

open SoSPlantedCSP.Reduction MeasureTheory in
theorem solution :
    ∃ S : Program, ∃ C : ℝ, 0 < C ∧
      (∀ (b : ℤˣ) (εhat : ℝ) (t : ℕ), 0 < εhat → εhat < 1 →
        ∀ ω : Tape, HaltsWithin S (encSplit b εhat t) ω ⌊C * 2 ^ t⌋₊) ∧
      (∀ (s : ℤˣ) (ε εhat : ℝ) (t : ℕ), 0 < εhat → εhat < 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ A : Set (Fin t → ℤˣ),
          jointProb (biasMass ε)
              (fun r ω => splitOut t (finalMem S (encSplit (s * r) εhat t) ω) ∈ A) ≤
            prob (iidMass (biasMass (((s : ℤ) : ℝ) * ε / (2 * (t : ℝ))))) (· ∈ A) +
              |εhat - ε|) := by
  refine ⟨E90.prog, 38, by norm_num, ?_, ?_⟩
  · intro b eh t _ _ ω
    refine ⟨20 + 17 * t + 1, ?_, (E90.final_state b eh t ω).1⟩
    apply Nat.le_floor
    have h1 : (t : ℝ) + 1 ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
    push_cast
    linarith
  · intro s ε eh t h0 h1 hε0 hε1 A
    classical
    set Af : Finset (Fin t → ℤˣ) := Finset.univ.filter (· ∈ A) with hAf
    have hE : ∀ r : ℤˣ, (tapeLaw {ω : Tape | splitOut t (finalMem E90.prog (encSplit (s * r) eh t) ω) ∈ A}).toReal
        = ∑ x ∈ Af, E90.Kf eh t (((s * r : ℤˣ) : ℤ) : ℝ) x := by
      intro r
      have : {ω : Tape | splitOut t (finalMem E90.prog (encSplit (s * r) eh t) ω) ∈ A} =
          {ω : Tape | splitOut t (finalMem E90.prog (encSplit (s * r) eh t) ω) ∈ Af} := by
        ext ω; simp [hAf]
      rw [this]; exact E90.split_prob (s * r) h0 h1 t Af
    have hJ : jointProb (biasMass ε)
        (fun r ω => splitOut t (finalMem E90.prog (encSplit (s * r) eh t) ω) ∈ A) =
        ∑ x ∈ Af, ∑ r : ℤˣ, biasMass ε r * E90.Kf eh t (((s * r : ℤˣ) : ℤ) : ℝ) x := by
      unfold jointProb
      simp only [hE, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hP : prob (iidMass (biasMass (((s : ℤ) : ℝ) * ε / (2 * (t : ℝ))))) (· ∈ A) =
        ∑ x ∈ Af, iidMass (biasMass (((s : ℤ) : ℝ) * ε / (2 * (t : ℝ)))) x := by
      unfold prob
      rw [hAf, Finset.sum_filter]
    rw [hJ, hP]
    exact E90.final_ineq h0 h1 ε hε0 hε1 t s Af
