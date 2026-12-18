-- Prove2me | solution 1 for NSWUGHard.AQ.eta_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:56.662112+00:00
-- url     : https://prove2.me/submissions/f9f7acd2-c240-441e-a009-527e2cd60750

import Mathlib
import Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3

noncomputable section
open Classical

namespace NSWUGHard.AQ.EtaFacts_pf
open NSWUGHard Finset

def S (q : ℕ) (w : Fin (q + 2) → Fin (q + 1)) : Prop :=
  ∀ k : Fin (q + 2), 2 ≤ (k : ℕ) → ((w k : ℕ)) = ((w 0 : ℕ) + ((k : ℕ) - 1) * (w 1 : ℕ)) % (q + 1)

lemma etaQ_eq (q : ℕ) (w : Fin (q + 2) → Fin (q + 1)) :
    etaQ q w = if S q w then 1 / ((q : ℝ) + 1) ^ 2 else 0 := by
  unfold etaQ S
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

def L (q : ℕ) (j : Fin (q + 2)) (a b : ℕ) : ℕ :=
  if (j : ℕ) = 0 then a else if (j : ℕ) = 1 then b else (a + ((j : ℕ) - 1) * b) % (q + 1)

lemma L_lt (q : ℕ) (j : Fin (q + 2)) (a b : ℕ) (ha : a < q + 1) (hb : b < q + 1) :
    L q j a b < q + 1 := by
  unfold L; split_ifs
  · exact ha
  · exact hb
  · exact Nat.mod_lt _ (by omega)

def g (q : ℕ) (x : Fin (q + 1) × Fin (q + 1)) : Fin (q + 2) → Fin (q + 1) :=
  fun j => ⟨L q j x.1 x.2, L_lt q j _ _ x.1.isLt x.2.isLt⟩

lemma g0 (q : ℕ) (x : Fin (q + 1) × Fin (q + 1)) : g q x 0 = x.1 := by
  apply Fin.ext; simp [g, L]

lemma g1 (q : ℕ) (x : Fin (q + 1) × Fin (q + 1)) : g q x 1 = x.2 := by
  apply Fin.ext; simp [g, L]

lemma g_S (q : ℕ) (x : Fin (q + 1) × Fin (q + 1)) : S q (g q x) := by
  intro k hk
  rw [g0, g1]
  simp only [g, L]
  rw [if_neg (by omega), if_neg (by omega)]

lemma S_eq_g (q : ℕ) (w : Fin (q + 2) → Fin (q + 1)) (hw : S q w) : g q (w 0, w 1) = w := by
  funext j
  apply Fin.ext
  simp only [g, L]
  split_ifs with h0 h1
  · have : j = 0 := Fin.ext h0
    subst this; rfl
  · have : j = 1 := Fin.ext (by simp [h1])
    subst this; rfl
  · exact (hw j (by omega)).symm

lemma g_inj (q : ℕ) : Function.Injective (g q) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [g0, g0] at h0; rw [g1, g1] at h1
  exact Prod.ext h0 h1

lemma sum_S (q : ℕ) (F : (Fin (q + 2) → Fin (q + 1)) → ℝ) :
    ∑ w, (if S q w then F w else 0) = ∑ x : Fin (q + 1) × Fin (q + 1), F (g q x) := by
  rw [← Finset.sum_filter]
  have : univ.filter (S q) = univ.image (g q) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hw; exact ⟨(w 0, w 1), S_eq_g q w hw⟩
    · rintro ⟨x, rfl⟩; exact g_S q x
  rw [this, Finset.sum_image (fun x _ y _ hxy => g_inj q hxy)]

def c0 (q : ℕ) (j : Fin (q + 2)) : ZMod (q + 1) := if (j : ℕ) = 1 then 0 else 1

def c1 (q : ℕ) (j : Fin (q + 2)) : ZMod (q + 1) :=
  if (j : ℕ) = 0 then 0 else if (j : ℕ) = 1 then 1 else (((j : ℕ) - 1 : ℕ) : ZMod (q + 1))

lemma cast_L (q : ℕ) (j : Fin (q + 2)) (a b : ℕ) :
    ((L q j a b : ℕ) : ZMod (q + 1)) = c0 q j * a + c1 q j * b := by
  unfold L c0 c1
  split_ifs with h0 h1
  · omega
  · simp
  · simp
  · rw [ZMod.natCast_mod]; push_cast; ring

lemma natCast_ne_zero (q : ℕ) (n : ℕ) (h1 : 1 ≤ n) (h2 : n < q + 1) :
    ((n : ℕ) : ZMod (q + 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma natCast_inj (q : ℕ) (a b : ℕ) (ha : a < q + 1) (hb : b < q + 1)
    (h : ((a : ℕ) : ZMod (q + 1)) = (b : ZMod (q + 1))) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

lemma det_ne (q : ℕ) (hp : (q + 1).Prime) (j1 j2 : Fin (q + 2)) (h : j1 ≠ j2) :
    c0 q j1 * c1 q j2 - c0 q j2 * c1 q j1 ≠ 0 := by
  haveI := Fact.mk hp
  have hj1 := j1.isLt
  have hj2 := j2.isLt
  have hne : (j1 : ℕ) ≠ (j2 : ℕ) := fun e => h (Fin.ext e)
  have key : ∀ n : ℕ, 1 ≤ n → n < q + 1 → ((n : ℕ) : ZMod (q + 1)) ≠ 0 :=
    fun n h1 h2 => natCast_ne_zero q n h1 h2
  rcases (show (j1 : ℕ) = 0 ∨ (j1 : ℕ) = 1 ∨ 2 ≤ (j1 : ℕ) by omega) with a | a | a <;>
  rcases (show (j2 : ℕ) = 0 ∨ (j2 : ℕ) = 1 ∨ 2 ≤ (j2 : ℕ) by omega) with b | b | b <;>
  (try omega) <;>
  (try have n10 : (j1 : ℕ) ≠ 0 := by omega) <;>
  (try have n11 : (j1 : ℕ) ≠ 1 := by omega) <;>
  (try have n20 : (j2 : ℕ) ≠ 0 := by omega) <;>
  (try have n21 : (j2 : ℕ) ≠ 1 := by omega) <;>
  simp [c0, c1, a, b, *] <;>
  first
    | done
    | exact key _ (by omega) (by omega)
    | (intro e; apply hne
       have := natCast_inj q _ _ (by omega) (by omega) e; omega)
    | (intro e; apply hne
       have := natCast_inj q _ _ (by omega) (by omega) (sub_eq_zero.1 e); omega)

lemma pair_inj (q : ℕ) (hp : (q + 1).Prime) (j1 j2 : Fin (q + 2)) (h : j1 ≠ j2) :
    Function.Injective (fun x : Fin (q + 1) × Fin (q + 1) => (g q x j1, g q x j2)) := by
  haveI := Fact.mk hp
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨e1, e2⟩ := hxy
  have f1 := congrArg (fun v : Fin (q + 1) => ((v : ℕ) : ZMod (q + 1))) e1
  have f2 := congrArg (fun v : Fin (q + 1) => ((v : ℕ) : ZMod (q + 1))) e2
  simp only [g, cast_L] at f1 f2
  have hd := det_ne q hp j1 j2 h
  set X : ZMod (q + 1) := ((x.1 : ℕ) : ZMod (q + 1)) - ((y.1 : ℕ) : ZMod (q + 1))
  set Y : ZMod (q + 1) := ((x.2 : ℕ) : ZMod (q + 1)) - ((y.2 : ℕ) : ZMod (q + 1))
  have hX : (c0 q j1 * c1 q j2 - c0 q j2 * c1 q j1) * X = 0 := by
    simp only [X]; linear_combination c1 q j2 * f1 - c1 q j1 * f2
  have hY : (c0 q j1 * c1 q j2 - c0 q j2 * c1 q j1) * Y = 0 := by
    simp only [Y]; linear_combination c0 q j1 * f2 - c0 q j2 * f1
  have hX0 : X = 0 := (mul_eq_zero.1 hX).resolve_left hd
  have hY0 : Y = 0 := (mul_eq_zero.1 hY).resolve_left hd
  apply Prod.ext
  · apply Fin.ext; exact natCast_inj q _ _ x.1.isLt y.1.isLt (sub_eq_zero.1 hX0)
  · apply Fin.ext; exact natCast_inj q _ _ x.2.isLt y.2.isLt (sub_eq_zero.1 hY0)

lemma pair_count (q : ℕ) (hp : (q + 1).Prime) (j1 j2 : Fin (q + 2)) (h : j1 ≠ j2)
    (s t : Fin (q + 1)) :
    (univ.filter (fun x : Fin (q + 1) × Fin (q + 1) => g q x j1 = s ∧ g q x j2 = t)).card = 1 := by
  have hinj := pair_inj q hp j1 j2 h
  have hbij : Function.Bijective (fun x : Fin (q + 1) × Fin (q + 1) => (g q x j1, g q x j2)) :=
    (Finite.injective_iff_bijective).1 hinj
  obtain ⟨x0, hx0⟩ := hbij.2 (s, t)
  rw [Finset.card_eq_one]
  refine ⟨x0, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    apply hinj
    rw [hx0]; simp [h1, h2]
  · rintro rfl
    simp only [Prod.mk.injEq] at hx0
    exact hx0

lemma zero_coord (q : ℕ) (hp : (q + 1).Prime) (w : Fin (q + 2) → Fin (q + 1)) (hw : S q w) :
    ∃ j, w j = 0 := by
  haveI := Fact.mk hp
  by_cases hb : (w 1 : ℕ) = 0
  · exact ⟨1, Fin.ext hb⟩
  set a : ℕ := (w 0 : ℕ)
  set b : ℕ := (w 1 : ℕ)
  have hbz : (b : ZMod (q + 1)) ≠ 0 := natCast_ne_zero q b (by omega) (w 1).isLt
  set c : ℕ := ((-(a : ZMod (q + 1))) * (b : ZMod (q + 1))⁻¹).val with hcdef
  have hclt : c < q + 1 := ZMod.val_lt _
  have hcc : ((c : ℕ) : ZMod (q + 1)) = -(a : ZMod (q + 1)) * (b : ZMod (q + 1))⁻¹ :=
    ZMod.natCast_zmod_val _
  by_cases hc : c = 0
  · refine ⟨0, Fin.ext ?_⟩
    have h1 : -(a : ZMod (q + 1)) * (b : ZMod (q + 1))⁻¹ = 0 := by rw [← hcc, hc]; simp
    have h2 : (a : ZMod (q + 1)) = 0 := by
      have := (mul_eq_zero.1 h1).resolve_right (inv_ne_zero hbz)
      exact neg_eq_zero.1 this
    have := natCast_inj q a 0 (w 0).isLt (by omega) (by simpa using h2)
    simpa [a] using this
  · refine ⟨⟨c + 1, by omega⟩, Fin.ext ?_⟩
    have hj := hw ⟨c + 1, by omega⟩ (by simp; omega)
    simp only [Nat.add_sub_cancel] at hj
    rw [hj]
    show (a + c * b) % (q + 1) = 0
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hcc]
    field_simp
    ring

end NSWUGHard.AQ.EtaFacts_pf

open NSWUGHard NSWUGHard.AQ.EtaFacts_pf in
theorem solution (q : ℕ) (hprime : (q + 1).Prime) :
    (∀ w, 0 ≤ etaQ q w) ∧
    (∀ j₁ j₂ : Fin (q + 2), j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin (q + 2) → Fin (q + 1) => w j₁ = s ∧ w j₂ = t),
        etaQ q w = 1 / ((q : ℝ) + 1) ^ 2) ∧
    (∀ w, etaQ q w ≠ 0 → ∃ j, w j = 0) := by
  refine ⟨fun w => ?_, fun j₁ j₂ h s t => ?_, fun w hw => ?_⟩
  · rw [etaQ_eq]; split_ifs <;> positivity
  · rw [Finset.sum_filter]
    have e : ∀ w : Fin (q + 2) → Fin (q + 1), (if w j₁ = s ∧ w j₂ = t then etaQ q w else 0) =
        if S q w then (if w j₁ = s ∧ w j₂ = t then 1 / ((q : ℝ) + 1) ^ 2 else 0) else 0 := by
      intro w; rw [etaQ_eq]; split_ifs <;> rfl
    simp_rw [e]
    rw [sum_S q (fun w => if w j₁ = s ∧ w j₂ = t then 1 / ((q : ℝ) + 1) ^ 2 else 0)]
    rw [← Finset.sum_filter, Finset.sum_const, pair_count q hprime j₁ j₂ h s t]
    simp
  · apply zero_coord q hprime w
    by_contra hS
    exact hw (by rw [etaQ_eq, if_neg hS])
