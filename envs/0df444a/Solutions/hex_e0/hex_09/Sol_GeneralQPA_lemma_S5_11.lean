-- Prove2me | solution 1 for GeneralQPA.lemma_S5_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:32:37.39562+00:00
-- url     : https://prove2.me/submissions/e92602f1-35de-4d52-9efe-71eac1ceba19

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open GeneralQPA

attribute [local instance] Classical.propDecidable

namespace S511

variable {d : ℕ} {Λ : Finset Box}

lemma genSchur_eq (p : Fin d → ℝ) (x : Λ → ℤ × ℤ) :
    genSchur Λ x p = ∑ w : Λ → Fin d,
      if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0 := by
  simp only [genSchur, genSchurF, one_mul]

lemma mono_nonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (w : Λ → Fin d) : 0 ≤ monomialG p w := by
  unfold monomialG; exact Finset.prod_nonneg (fun k _ => pow_nonneg (hp k) _)

lemma pos_iff (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Λ → ℤ × ℤ) :
    0 < genSchur Λ x p ↔ ∃ w, IsGWT Λ w ∧ SatisfiesConstraint x w ∧ 0 < monomialG p w := by
  rw [genSchur_eq]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have : ∑ w : Λ → Fin d,
        (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      split_ifs with hw
      · exact hcon w hw.1 hw.2
      · exact le_refl 0
    linarith
  · rintro ⟨w, hw1, hw2, hw3⟩
    calc (0 : ℝ) < (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0) := by
          rw [if_pos ⟨hw1, hw2⟩]; exact hw3
      _ ≤ _ := Finset.single_le_sum (f := fun w : Λ → Fin d =>
            if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0)
          (fun w _ => by
            show 0 ≤ (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0)
            split_ifs
            · exact mono_nonneg p hp w
            · exact le_refl 0) (Finset.mem_univ w)

lemma mono_pos_iff (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (w : Λ → Fin d) :
    0 < monomialG p w ↔ ∀ b, 0 < p (w b) := by
  unfold monomialG
  constructor
  · intro h b
    rcases lt_or_eq_of_le (hp (w b)) with h1 | h1
    · exact h1
    · exfalso
      have hc : 0 < countG w (w b) := by
        unfold countG
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have : ∏ k, p k ^ countG w k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (w b)) (by rw [← h1]; exact zero_pow (by omega))
      linarith
  · intro h
    apply Finset.prod_pos
    intro k _
    by_cases hc : countG w k = 0
    · rw [hc, pow_zero]; exact one_pos
    · have : 0 < countG w k := Nat.pos_of_ne_zero hc
      unfold countG at this
      obtain ⟨b, hb⟩ := Finset.card_pos.mp this
      rw [Finset.mem_filter] at hb
      rw [← hb.2]
      exact pow_pos (h b) _

def vmax (w w' : Λ → Fin d) : Λ → Fin d := fun b => max (w b) (w' b)

lemma vmax_gwt (w w' : Λ → Fin d) (hw : IsGWT Λ w) (hw' : IsGWT Λ w') : IsGWT Λ (vmax w w') := by
  refine ⟨fun a b h1 h2 => max_le_max (hw.1 a b h1 h2) (hw'.1 a b h1 h2), fun a b h1 h2 => ?_⟩
  simp only [vmax]
  have e1 := hw.2 a b h1 h2
  have e2 := hw'.2 a b h1 h2
  exact max_lt (lt_of_lt_of_le e1 (le_max_left _ _)) (lt_of_lt_of_le e2 (le_max_right _ _))

/-- The admissible region and the distance to `x'`. -/
def InS (x x' y : Λ → ℤ × ℤ) : Prop :=
  (∀ b, (x b).1 ≤ (y b).1 ∧ (y b).1 ≤ (x' b).1 ∧ (x b).2 ≤ (y b).2 ∧ (y b).2 ≤ (x' b).2) ∧
    ((∀ b, (y b).1 = (x b).1) ∨ (∀ b, (y b).2 = (x' b).2))

def cdist (x' y : Λ → ℤ × ℤ) : ℤ := ∑ b, ((x' b).1 - (y b).1 + ((x' b).2 - (y b).2))

lemma cdist_update (x' y : Λ → ℤ × ℤ) (b : Λ) (v : ℤ × ℤ) :
    cdist x' (Function.update y b v) =
      cdist x' y - ((x' b).1 - (y b).1 + ((x' b).2 - (y b).2)) +
        ((x' b).1 - v.1 + ((x' b).2 - v.2)) := by
  unfold cdist
  have h : ∀ c, ((x' c).1 - (Function.update y b v c).1 + ((x' c).2 - (Function.update y b v c).2)) =
      ((x' c).1 - (y c).1 + ((x' c).2 - (y c).2)) +
        (if c = b then (((x' b).1 - v.1 + ((x' b).2 - v.2)) -
          ((x' b).1 - (y b).1 + ((x' b).2 - (y b).2))) else 0) := by
    intro c
    by_cases hc : c = b
    · subst hc; simp
    · rw [Function.update_of_ne hc, if_neg hc, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma path_exists (x x' : Λ → ℤ × ℤ) :
    ∀ n : ℕ, ∀ y, InS x x' y → cdist x' y = n →
      ∃ (N : ℕ) (z : ℕ → Λ → ℤ × ℤ), z 0 = y ∧ z N = x' ∧
        (∀ j < N, ∃ b : Λ, (z (j + 1) = Function.update (z j) b ((z j b).1 + 1, (z j b).2)) ∨
          (z (j + 1) = Function.update (z j) b ((z j b).1, (z j b).2 + 1))) ∧
        ∀ j ≤ N, InS x x' (z j) := by
  intro n
  induction n with
  | zero =>
    intro y hy hd
    have hterm : ∀ b, (x' b).1 - (y b).1 + ((x' b).2 - (y b).2) = 0 := by
      have hnn : ∀ b ∈ Finset.univ, 0 ≤ (x' b).1 - (y b).1 + ((x' b).2 - (y b).2) := by
        intro b _
        have := hy.1 b
        omega
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by unfold cdist at hd; exact_mod_cast hd)
      exact fun b => this b (Finset.mem_univ b)
    have hyx : y = x' := by
      funext b
      have h1 := hterm b
      have h2 := hy.1 b
      exact Prod.ext (by omega) (by omega)
    refine ⟨0, fun _ => y, rfl, hyx, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => hy⟩
  | succ n ih =>
    intro y hy hd
    -- choose a step
    obtain ⟨y', hstep, hy', hd'⟩ : ∃ y', (∃ b : Λ,
        (y' = Function.update y b ((y b).1 + 1, (y b).2)) ∨
          (y' = Function.update y b ((y b).1, (y b).2 + 1))) ∧ InS x x' y' ∧ cdist x' y' = n := by
      by_cases hA : ∃ b, (y b).2 < (x' b).2
      · obtain ⟨b, hb⟩ := hA
        have hlow : ∀ c, (y c).1 = (x c).1 := by
          rcases hy.2 with h | h
          · exact h
          · exfalso; have := h b; omega
        refine ⟨Function.update y b ((y b).1, (y b).2 + 1), ⟨b, Or.inr rfl⟩, ⟨?_, ?_⟩, ?_⟩
        · intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; have := hy.1 c; omega
          · rw [Function.update_of_ne hc]; exact hy.1 c
        · left
          intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; exact hlow c
          · rw [Function.update_of_ne hc]; exact hlow c
        · rw [cdist_update]; push_cast at hd ⊢; linarith
      · push Not at hA
        have hup : ∀ c, (y c).2 = (x' c).2 := fun c => le_antisymm (hy.1 c).2.2.2 (hA c)
        have hB : ∃ b, (y b).1 < (x' b).1 := by
          by_contra hcon
          push Not at hcon
          have : cdist x' y = 0 := by
            unfold cdist
            apply Finset.sum_eq_zero
            intro c _
            have := hcon c; have := hup c; have := hy.1 c
            omega
          rw [this] at hd
          push_cast at hd
          omega
        obtain ⟨b, hb⟩ := hB
        refine ⟨Function.update y b ((y b).1 + 1, (y b).2), ⟨b, Or.inl rfl⟩, ⟨?_, ?_⟩, ?_⟩
        · intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; have := hy.1 c; omega
          · rw [Function.update_of_ne hc]; exact hy.1 c
        · right
          intro c
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self]; exact hup c
          · rw [Function.update_of_ne hc]; exact hup c
        · rw [cdist_update]; push_cast at hd ⊢; linarith
    obtain ⟨N, z, hz0, hzN, hzstep, hzS⟩ := ih y' hy' hd'
    refine ⟨N + 1, fun j => if j = 0 then y else z (j - 1), by simp, by simp [hzN], ?_, ?_⟩
    · intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp only [if_true, show (0 + 1 = 0) = False from by simp, if_false, Nat.add_sub_cancel]
        rw [hz0]
        exact hstep
      · have hj1 : j - 1 < N := by omega
        obtain ⟨b, hb⟩ := hzstep (j - 1) hj1
        refine ⟨b, ?_⟩
        have e1 : j + 1 ≠ 0 := by omega
        have e2 : j ≠ 0 := by omega
        simp only [e1, e2, if_false, show j + 1 - 1 = j - 1 + 1 from by omega]
        exact hb
    · intro j hj
      by_cases h0 : j = 0
      · subst h0; simp only [if_true]; exact hy
      · simp only [h0, if_false]; exact hzS (j - 1) (by omega)

end S511

open S511 in
theorem solution {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ) (hx : IsConstraint d x) (hx' : IsConstraint d x')
    (hle : ConstraintLE x x') (hs : 0 < genSchur Λ x p) (hs' : 0 < genSchur Λ x' p) :
    ∃ (N : ℕ) (y : ℕ → Λ → ℤ × ℤ), y 0 = x ∧ y N = x' ∧
      (∀ j < N, ∃ b : Λ, (y (j + 1) = Function.update (y j) b ((y j b).1 + 1, (y j b).2)) ∨
          (y (j + 1) = Function.update (y j) b ((y j b).1, (y j b).2 + 1))) ∧
      ∀ j ≤ N, 0 < genSchur Λ (y j) p := by
  obtain ⟨w, hw1, hw2, hw3⟩ := (pos_iff p hp x).mp hs
  obtain ⟨w', hw1', hw2', hw3'⟩ := (pos_iff p hp x').mp hs'
  have hxS : InS x x' x := ⟨fun b => ⟨le_refl _, (hle b).1, le_refl _, (hle b).2⟩,
    Or.inl (fun b => rfl)⟩
  have hdnn : 0 ≤ cdist x' x := by
    unfold cdist
    apply Finset.sum_nonneg
    intro b _
    have := hle b
    omega
  obtain ⟨N, z, hz0, hzN, hzstep, hzS⟩ :=
    path_exists x x' (cdist x' x).toNat x hxS (Int.toNat_of_nonneg hdnn).symm
  refine ⟨N, z, hz0, hzN, hzstep, fun j hj => ?_⟩
  have hS := hzS j hj
  rw [pos_iff p hp]
  rcases hS.2 with hl | hu
  · refine ⟨w, hw1, fun b => ⟨?_, ?_⟩, hw3⟩
    · rw [hl b]; exact (hw2 b).1
    · exact le_trans (hw2 b).2 (hS.1 b).2.2.1
  · refine ⟨vmax w w', vmax_gwt w w' hw1 hw1', fun b => ⟨?_, ?_⟩, ?_⟩
    · simp only [vmax]
      have h1 := (hS.1 b).2.1
      have h2 := (hw2' b).1
      have h3 : ((w' b : ℕ) : ℤ) ≤ ((max (w b) (w' b) : Fin d) : ℕ) := by
        exact_mod_cast le_max_right (w b) (w' b)
      linarith
    · simp only [vmax]
      rw [hu b]
      rcases le_total (w b) (w' b) with h | h
      · rw [max_eq_right h]; exact (hw2' b).2
      · rw [max_eq_left h]; exact le_trans (hw2 b).2 (hle b).2
    · rw [mono_pos_iff p hp] at hw3 hw3' ⊢
      intro b
      simp only [vmax]
      rcases le_total (w b) (w' b) with h | h
      · rw [max_eq_right h]; exact hw3' b
      · rw [max_eq_left h]; exact hw3 b
