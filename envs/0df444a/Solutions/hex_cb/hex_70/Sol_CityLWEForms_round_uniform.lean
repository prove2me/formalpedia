-- Prove2me | solution 1 for CityLWEForms.round_uniform
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:27.482627+00:00
-- url     : https://prove2.me/submissions/57298fd7-b113-4405-b223-db2e12a171f0

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

namespace CityLWEForms

open Matrix

theorem prob_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_nonneg' {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem prob_congr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  simp only [prob_eq]
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by intro a ha; simpa [← h] using ha)
    (by intro a _ b _ hab; exact e.injective hab)
    (by intro b hb; exact ⟨e.symm b, by simpa [h] using hb, by simp⟩)

theorem prob_fst {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun x : Ω × R => E x.1) = prob E := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : Ω × R => E x.1)) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext x; simp
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hR]

theorem prob_pull {Ω Ω' R : Type} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω ≃ Ω' × R) (F : Ω → Prop) (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω).1) :
    prob F = prob E :=
  (prob_congr_equiv e F _ h).trans (prob_fst E)

theorem prob_and_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    prob (fun x : X × Y => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : X × Y => P x.1 ∧ Q x.2)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem prob_le_add {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, F ω → G ω ∨ Bad ω) : prob F ≤ prob G + prob Bad := by
  classical
  simp only [prob_eq]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) ∪ (Finset.univ.filter Bad) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

theorem prob_mono {Ω : Type} [Fintype Ω] (F G : Ω → Prop) (h : ∀ ω, F ω → G ω) :
    prob F ≤ prob G := by
  classical
  simp only [prob_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card this

theorem prob_abs_sub_le {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (F ω ↔ G ω)) : |prob F - prob G| ≤ prob Bad := by
  have h1 := prob_le_add F G Bad (fun ω hF => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).1 hF))
  have h2 := prob_le_add G F Bad (fun ω hG => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).2 hG))
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_snd_le {C Ω : Type} [Fintype C] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : C × Ω => E x.2) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · have : prob (fun x : C × Ω => E x.2) = 0 := by
      simp only [prob_eq]; simp
    rw [this]; exact prob_nonneg' E
  · exact le_of_eq (prob_pull (Equiv.prodComm C Ω) _ E (fun ω => Iff.rfl))

theorem prob_exists_le_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  classical
  simp only [prob_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => ∃ i, E i ω)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card this).trans Finset.card_biUnion_le
  exact_mod_cast h2

theorem round_uniform_aux {q p : ℕ} [NeZero q] (hp : p ∣ q) (y : ZMod p) :
    prob (fun u : ZMod q => rnd p u = y) = 1 / (p : ℝ) := by
  classical
  obtain ⟨d, rfl⟩ := hp
  have hq : p * d ≠ 0 := NeZero.ne _
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hq
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hq
  haveI : NeZero p := ⟨hp0⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  rw [prob_eq]
  have hiff : ∀ u : ZMod (p * d), rnd p u = y ↔ u.val / d = y.val := by
    intro u
    unfold rnd
    rw [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hp0)]
    have hlt : u.val / d < p := by
      rw [Nat.div_lt_iff_lt_mul hdpos]; exact u.val_lt
    constructor
    · intro h; rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    · intro h; rw [h, ZMod.natCast_zmod_val]
  have hcard : (Finset.univ.filter (fun u : ZMod (p * d) => rnd p u = y)).card = d := by
    simp only [hiff]
    conv_rhs => rw [← Finset.card_range d]
    apply Finset.card_bij (fun u _ => u.val % d)
    · intro u _; exact Finset.mem_range.2 (Nat.mod_lt _ hdpos)
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      apply ZMod.val_injective
      rw [← Nat.div_add_mod a.val d, ← Nat.div_add_mod b.val d, ha, hb, hab]
    · intro r hr
      have hr' : r < d := Finset.mem_range.1 hr
      have hy : y.val < p := y.val_lt
      have hlt : d * y.val + r < p * d := by
        calc d * y.val + r < d * y.val + d := by omega
          _ = (y.val + 1) * d := by ring
          _ ≤ p * d := Nat.mul_le_mul_right d hy
      refine ⟨((d * y.val + r : ℕ) : ZMod (p * d)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hr',
          add_zero]
      · show ((d * y.val + r : ℕ) : ZMod (p * d)).val % d = r
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
  rw [hcard, ZMod.card]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  push_cast
  field_simp

end CityLWEForms

open CityLWEForms Matrix in
theorem solution {q p : ℕ} [NeZero q] (hp : p ∣ q) (y : ZMod p) :
    prob (fun u : ZMod q => rnd p u = y) = 1 / (p : ℝ) :=
  CityLWEForms.round_uniform_aux hp y
