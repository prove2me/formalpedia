-- Prove2me | solution 1 for IDPDilation.vertex_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:34.622884+00:00
-- url     : https://prove2.me/submissions/4e0a4e63-43d2-4504-a9e2-d672e608830d

import Mathlib

namespace IDPDilation.VDAux

open Finset

variable {m n : ℕ}

def InQ (B : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, B i j * x j = e i

def Basic (B : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  LinearIndependent ℝ (fun j : {j : Fin n // u j ≠ 0} => fun i => B i j.1)

noncomputable def supp (v : Fin n → ℝ) : Finset (Fin n) := univ.filter (fun j => v j ≠ 0)

theorem eq_add {B : Matrix (Fin m) (Fin n) ℝ} {e : Fin m → ℝ} {y d : Fin n → ℝ}
    (hy : ∀ i, ∑ j, B i j * y j = e i) (hd : ∀ i, ∑ j, B i j * d j = 0) (t : ℝ) :
    ∀ i, ∑ j, B i j * (y j + t * d j) = e i := by
  intro i
  have : ∑ j, B i j * (y j + t * d j) = ∑ j, B i j * y j + t * ∑ j, B i j * d j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hy i, hd i, mul_zero, add_zero]

theorem ray {B : Matrix (Fin m) (Fin n) ℝ} {e : Fin m → ℝ}
    (hbdd : ∃ R : ℝ, ∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, B i j * x' j = e i) →
      ∀ j, x' j ≤ R)
    {y d : Fin n → ℝ} (hy : InQ B e y) (hd : ∀ i, ∑ j, B i j * d j = 0)
    (hne : ∃ j, d j ≠ 0) : ∃ j, d j < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨j0, hj0⟩ := hne
  have hpos : 0 < d j0 := lt_of_le_of_ne (hc j0) (Ne.symm hj0)
  set t := (|R| + 1) / d j0 with ht
  have htn : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have h : y j0 + t * d j0 ≤ R := hR (fun j => y j + t * d j)
    (fun j => add_nonneg (hy.1 j) (mul_nonneg htn (hc j))) (eq_add hy.2 hd t) j0
  have h2 : t * d j0 = |R| + 1 := by rw [ht, div_mul_cancel₀ _ hpos.ne']
  have := hy.1 j0
  have := le_abs_self R
  linarith

theorem push {B : Matrix (Fin m) (Fin n) ℝ} {e : Fin m → ℝ} {y d : Fin n → ℝ}
    (hy : InQ B e y) (hd : ∀ i, ∑ j, B i j * d j = 0) (hsub : ∀ j, y j = 0 → d j = 0)
    (hneg : ∃ j, d j < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ InQ B e (fun j => y j + t * d j) ∧
      (supp (fun j => y j + t * d j)).card < (supp y).card ∧
      ∀ j, y j = 0 → y j + t * d j = 0 := by
  classical
  have hPne : (univ.filter (fun j => d j < 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hneg; exact ⟨j, by simp [hj]⟩
  obtain ⟨j1, hj1P, hmin⟩ := (univ.filter (fun j => d j < 0)).exists_min_image
    (fun j => y j / (-d j)) hPne
  have hd1 : d j1 < 0 := (mem_filter.mp hj1P).2
  set t := y j1 / (-d j1) with ht
  have htn : 0 ≤ t := div_nonneg (hy.1 j1) (by linarith)
  have hz : ∀ j, y j = 0 → y j + t * d j = 0 := by
    intro j hj; rw [hj, hsub j hj, mul_zero, add_zero]
  have hy1 : y j1 + t * d j1 = 0 := by
    have : t * (-d j1) = y j1 := by rw [ht, div_mul_cancel₀ _ (by linarith)]
    linarith
  have hy1ne : y j1 ≠ 0 := by
    intro h; have := hsub j1 h; linarith
  refine ⟨t, htn, ⟨?_, eq_add hy.2 hd t⟩, ?_, hz⟩
  · intro j
    rcases le_or_gt 0 (d j) with h | h
    · exact add_nonneg (hy.1 j) (mul_nonneg htn h)
    · have hle : t ≤ y j / (-d j) := hmin j (by simp [h])
      have := (le_div_iff₀ (neg_pos.mpr h)).mp hle
      show 0 ≤ y j + t * d j
      linarith
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j1, by simp [supp, hy1ne], by simp [supp, hy1]⟩
    · intro j hj
      simp only [supp, mem_filter, mem_univ, true_and] at hj ⊢
      intro h; exact hj (hz j h)

theorem basic_below {B : Matrix (Fin m) (Fin n) ℝ} {e : Fin m → ℝ}
    (hbdd : ∃ R : ℝ, ∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, B i j * x' j = e i) →
      ∀ j, x' j ≤ R) :
    ∀ s : ℕ, ∀ y, InQ B e y → (supp y).card = s →
      ∃ u, InQ B e u ∧ Basic B u ∧ ∀ j, y j = 0 → u j = 0 := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y hy hs
    by_cases hb : Basic B y
    · exact ⟨y, hy, hb, fun j h => h⟩
    · obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hb
      let z : Fin n → ℝ := fun j => if h : y j ≠ 0 then g ⟨j, h⟩ else 0
      have hzB : ∀ i, ∑ j, B i j * z j = 0 := by
        intro i
        have hgi := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
        rw [← Fintype.sum_subtype_add_sum_subtype (fun j => y j ≠ 0) (fun j => B i j * z j)]
        have h1 : ∑ a : {j // y j ≠ 0}, B i a.1 * z a.1 = ∑ a : {j // y j ≠ 0}, g a * B i a.1 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [z, dif_pos a.2]; ring
        have h2 : ∑ a : {j // ¬ y j ≠ 0}, B i a.1 * z a.1 = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          simp only [z, dif_neg a.2, mul_zero]
        rw [h1, h2, hgi, add_zero]
      have hzne : ∃ j, z j ≠ 0 := ⟨k.1, by simp only [z, dif_pos k.2]; exact hk⟩
      have hzsub : ∀ j, y j = 0 → z j = 0 := by
        intro j hj; simp only [z]; rw [dif_neg (not_not.mpr hj)]
      obtain ⟨t, _, hy', hcard, hz'⟩ := push hy hzB hzsub (ray hbdd hy hzB hzne)
      obtain ⟨u, hu, hub, husub⟩ := ih _ (hs ▸ hcard) _ hy' rfl
      exact ⟨u, hu, hub, fun j hj => husub j (hz' j hj)⟩

theorem dom {B : Matrix (Fin m) (Fin n) ℝ} {e : Fin m → ℝ}
    (hbdd : ∃ R : ℝ, ∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, B i j * x' j = e i) →
      ∀ j, x' j ≤ R) :
    ∀ s : ℕ, ∀ x, InQ B e x → (supp x).card ≤ s →
      ∃ u, InQ B e u ∧ Basic B u ∧ ∀ j, u j ≤ ((s : ℝ) + 1) * x j := by
  classical
  intro s
  induction s with
  | zero =>
    intro x hx hs
    obtain ⟨u, hu, hub, hsub⟩ := basic_below hbdd _ x hx rfl
    have hx0 : ∀ j, x j = 0 := by
      intro j
      by_contra h
      have : j ∈ supp x := by simp [supp, h]
      have := Finset.card_pos.mpr ⟨j, this⟩
      omega
    refine ⟨u, hu, hub, fun j => ?_⟩
    rw [hsub j (hx0 j), hx0 j]; simp
  | succ s ih =>
    intro x hx hs
    obtain ⟨u, hu, hub, hsub⟩ := basic_below hbdd _ x hx rfl
    by_cases hxu : ∀ j, x j = u j
    · refine ⟨u, hu, hub, fun j => ?_⟩
      rw [← hxu j]
      have := hx.1 j
      push_cast
      nlinarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    · push Not at hxu
      obtain ⟨j0, hj0⟩ := hxu
      let d : Fin n → ℝ := fun j => x j - u j
      have hdB : ∀ i, ∑ j, B i j * d j = 0 := by
        intro i
        simp only [d, mul_sub, Finset.sum_sub_distrib, hx.2 i, hu.2 i, sub_self]
      have hdne : ∃ j, d j ≠ 0 := ⟨j0, sub_ne_zero.mpr hj0⟩
      have hdsub : ∀ j, x j = 0 → d j = 0 := by
        intro j hj; simp only [d, hj, hsub j hj, sub_self]
      obtain ⟨t, htn, hx', hcard, _⟩ := push hx hdB hdsub (ray hbdd hx hdB hdne)
      obtain ⟨u', hu', hub', hle'⟩ := ih _ hx' (by omega)
      have hsn : (0:ℝ) ≤ s := Nat.cast_nonneg s
      by_cases ht : 1 ≤ ((s:ℝ) + 1) * t
      · refine ⟨u, hu, hub, fun j => ?_⟩
        have hxj := hx.1 j
        have hx'j : 0 ≤ x j + t * (x j - u j) := hx'.1 j
        have htpos : 0 < t := by
          rcases htn.lt_or_eq with h | h
          · exact h
          · rw [← h] at ht; simp at ht; linarith
        push_cast
        by_contra hc
        push Not at hc
        have := mul_pos htpos (sub_pos.mpr hc)
        nlinarith [mul_nonneg hxj (sub_nonneg.mpr ht)]
      · push Not at ht
        refine ⟨u', hu', hub', fun j => ?_⟩
        have hxj := hx.1 j
        have huj := hu.1 j
        have h1 : u' j ≤ ((s:ℝ) + 1) * (x j + t * (x j - u j)) := hle' j
        push_cast
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (s:ℝ) + 1) (mul_nonneg htn huj),
          mul_nonneg hxj (sub_nonneg.mpr ht.le)]

end IDPDilation.VDAux

theorem solution {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → ℝ)
    (hbdd : ∃ R : ℝ, ∀ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) → (∀ i, ∑ j, B i j * x' j = e i) →
      ∀ j, x' j ≤ R)
    (x : Fin n → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx : ∀ i, ∑ j, B i j * x j = e i) :
    ∃ u : Fin n → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ i, ∑ j, B i j * u j = e i) ∧
      LinearIndependent ℝ (fun j : {j : Fin n // u j ≠ 0} => fun i => B i j.1) ∧
      ∀ j, u j ≤ ((n : ℝ) + 1) * x j := by
  obtain ⟨u, hu, hub, hle⟩ := IDPDilation.VDAux.dom hbdd n x ⟨hx0, hx⟩
    (by simpa using Finset.card_le_univ (IDPDilation.VDAux.supp x))
  exact ⟨u, hu.1, hu.2, hub, hle⟩
