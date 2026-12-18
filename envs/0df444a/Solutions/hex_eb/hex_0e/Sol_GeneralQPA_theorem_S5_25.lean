-- Prove2me | solution 1 for GeneralQPA.theorem_S5_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:42:27.587717+00:00
-- url     : https://prove2.me/submissions/4224c791-0545-4803-aa2f-542b8c10eac9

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

theorem chain {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ)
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

end S511

namespace S513

open S511

variable {d : ℕ} {Λ : Finset Box}

lemma mono_eq_prod (p : Fin d → ℝ) (w : Λ → Fin d) : monomialG p w = ∏ b, p (w b) := by
  unfold monomialG countG
  rw [Finset.prod_comp (s := Finset.univ) (f := p) (g := w)]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro k _ hk
  have : (Finset.univ.filter fun b : Λ => w b = k) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    exact hk (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
  rw [this, Finset.card_empty, pow_zero]

def valid (y : Λ → ℤ × ℤ) (w : Λ → Fin d) : Prop := IsGWT Λ w ∧ SatisfiesConstraint y w

noncomputable def μw (p : Fin d → ℝ) (y : Λ → ℤ × ℤ) (w : Λ → Fin d) : ℝ :=
  if valid y w then monomialG p w else 0

lemma μw_nonneg (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (w : Λ → Fin d) :
    0 ≤ μw p y w := by
  unfold μw; split_ifs
  · exact mono_nonneg p hp w
  · exact le_refl 0

lemma valid_inf (y : Λ → ℤ × ℤ) (w w' : Λ → Fin d) (hw : valid y w) (hw' : valid y w') :
    valid y (w ⊓ w') := by
  refine ⟨⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · simp only [Pi.inf_apply]
    exact min_le_min (hw.1.1 a b h1 h2) (hw'.1.1 a b h1 h2)
  · simp only [Pi.inf_apply]
    have e1 := hw.1.2 a b h1 h2
    have e2 := hw'.1.2 a b h1 h2
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) e1) (lt_of_le_of_lt (min_le_right _ _) e2)
  · simp only [Pi.inf_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [min_eq_left h]; exact (hw.2 b).1
    · rw [min_eq_right h]; exact (hw'.2 b).1
  · simp only [Pi.inf_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [min_eq_left h]; exact (hw.2 b).2
    · rw [min_eq_right h]; exact (hw'.2 b).2

lemma valid_sup (y : Λ → ℤ × ℤ) (w w' : Λ → Fin d) (hw : valid y w) (hw' : valid y w') :
    valid y (w ⊔ w') := by
  refine ⟨⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · simp only [Pi.sup_apply]
    exact max_le_max (hw.1.1 a b h1 h2) (hw'.1.1 a b h1 h2)
  · simp only [Pi.sup_apply]
    have e1 := hw.1.2 a b h1 h2
    have e2 := hw'.1.2 a b h1 h2
    exact max_lt (lt_of_lt_of_le e1 (le_max_left _ _)) (lt_of_lt_of_le e2 (le_max_right _ _))
  · simp only [Pi.sup_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [max_eq_right h]; exact (hw'.2 b).1
    · rw [max_eq_left h]; exact (hw.2 b).1
  · simp only [Pi.sup_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [max_eq_right h]; exact (hw'.2 b).2
    · rw [max_eq_left h]; exact (hw.2 b).2

lemma logsup (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (w w' : Λ → Fin d) :
    μw p y w * μw p y w' ≤ μw p y (w ⊓ w') * μw p y (w ⊔ w') := by
  by_cases hv : valid y w ∧ valid y w'
  · unfold μw
    rw [if_pos hv.1, if_pos hv.2, if_pos (valid_inf y w w' hv.1 hv.2),
      if_pos (valid_sup y w w' hv.1 hv.2)]
    apply le_of_eq
    rw [mono_eq_prod, mono_eq_prod, mono_eq_prod, mono_eq_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    simp only [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (w b) (w' b) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  · have h0 : μw p y w * μw p y w' = 0 := by
      unfold μw
      rcases not_and_or.mp hv with h | h
      · rw [if_neg h, zero_mul]
      · rw [if_neg h, mul_zero]
    rw [h0]
    exact mul_nonneg (μw_nonneg p hp y _) (μw_nonneg p hp y _)

lemma sum_μ (p : Fin d → ℝ) (y : Λ → ℤ × ℤ) : ∑ w, μw p y w = genSchur Λ y p := by
  rw [genSchur_eq]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : IsGWT Λ w ∧ SatisfiesConstraint y w
  · simp only [μw, valid, h, and_self, if_true]
  · have h' : ¬ valid y w := h
    simp only [μw, h', if_false]
    rw [if_neg h]

lemma sum_μF (p : Fin d → ℝ) (y : Λ → ℤ × ℤ) (F : (Λ → Fin d) → ℝ) (c : ℝ) :
    ∑ w, μw p y w * (F w + c) = genSchurF Λ y F p + c * genSchur Λ y p := by
  rw [genSchur_eq, Finset.mul_sum, genSchurF, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : IsGWT Λ w ∧ SatisfiesConstraint y w
  · have h' : valid y w := h
    simp only [μw, h', if_true, if_pos h]
    ring
  · have h' : ¬ valid y w := h
    simp only [μw, h', if_false, if_neg h]
    ring

lemma avg_le_of (Z Z' SF SF' : ℝ) (hZ : 0 < Z) (hZ' : 0 < Z') (h : SF * Z' ≤ Z * SF') :
    SF / Z ≤ SF' / Z' := by
  rw [div_le_div_iff₀ hZ hZ']; linarith

lemma exists_shift (F : (Λ → Fin d) → ℝ) : ∃ c : ℝ, ∀ w, 0 ≤ F w + c := by
  refine ⟨∑ w, |F w|, fun w => ?_⟩
  have : |F w| ≤ ∑ w, |F w| :=
    Finset.single_le_sum (f := fun w => |F w|) (fun w _ => abs_nonneg _) (Finset.mem_univ w)
  have := neg_abs_le (F w)
  linarith

lemma step_lower (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (b : Λ)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) (hs : 0 < genSchur Λ y p)
    (hs' : 0 < genSchur Λ (Function.update y b ((y b).1 + 1, (y b).2)) p) :
    weylAvgG Λ y F p ≤ weylAvgG Λ (Function.update y b ((y b).1 + 1, (y b).2)) F p := by
  set y' := Function.update y b ((y b).1 + 1, (y b).2) with hy'
  obtain ⟨c, hc⟩ := exists_shift F
  set g : (Λ → Fin d) → ℝ := fun w => if (y b).1 + 1 ≤ ((w b : ℕ) : ℤ) then 1 else 0 with hgdef
  have hvalid' : ∀ w : Λ → Fin d, valid y' w ↔ valid y w ∧ (y b).1 + 1 ≤ ((w b : ℕ) : ℤ) := by
    intro w
    unfold valid SatisfiesConstraint
    constructor
    · rintro ⟨hg, hs⟩
      refine ⟨⟨hg, fun c' => ?_⟩, ?_⟩
      · by_cases hc' : c' = b
        · subst hc'
          have := hs c'
          rw [hy', Function.update_self] at this
          simp only at this
          exact ⟨by linarith [this.1], this.2⟩
        · have := hs c'
          rwa [hy', Function.update_of_ne hc'] at this
      · have := hs b
        rw [hy', Function.update_self] at this
        exact this.1
    · rintro ⟨⟨hg, hs⟩, hb⟩
      refine ⟨hg, fun c' => ?_⟩
      by_cases hc' : c' = b
      · subst hc'
        rw [hy', Function.update_self]
        exact ⟨hb, (hs c').2⟩
      · rw [hy', Function.update_of_ne hc']; exact hs c'
  have hfkg := fkg (μ := μw p y) (f := fun w => F w + c) (g := g)
    (fun w => μw_nonneg p hp y w) (fun w => hc w)
    (fun w => by simp only [hgdef]; split_ifs <;> norm_num)
    (fun w w' hww' => by simp only; linarith [hF w w' hww'])
    (fun w w' hww' => by
      simp only [hgdef]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2
        exact le_trans h1 (by exact_mod_cast hww' b)
      · norm_num
      · exact le_refl _)
    (logsup p hp y)
  have hterm : ∀ w : Λ → Fin d, ∀ t : ℝ, μw p y w * (t * g w) = μw p y' w * t := by
    intro w t
    unfold μw
    simp only [hgdef]
    by_cases h1 : valid y w
    · by_cases h2 : (y b).1 + 1 ≤ ((w b : ℕ) : ℤ)
      · have h3 : valid y' w := (hvalid' w).mpr ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos h3]; ring
      · have h3 : ¬ valid y' w := fun h => h2 ((hvalid' w).mp h).2
        rw [if_pos h1, if_neg h2, if_neg h3]; ring
    · have h3 : ¬ valid y' w := fun h => h1 ((hvalid' w).mp h).1
      rw [if_neg h1, if_neg h3]; ring
  have e1 : ∑ w, μw p y w * g w = genSchur Λ y' p := by
    rw [← sum_μ p y']
    apply Finset.sum_congr rfl
    intro w _
    have := hterm w 1
    rw [one_mul, mul_one] at this
    exact this
  have e2 : ∑ w, μw p y w * ((F w + c) * g w) = genSchurF Λ y' F p + c * genSchur Λ y' p := by
    rw [← sum_μF p y' F c]
    apply Finset.sum_congr rfl
    intro w _
    exact hterm w (F w + c)
  rw [sum_μF, e1, sum_μ, e2] at hfkg
  unfold weylAvgG
  rw [if_neg (ne_of_gt hs), if_neg (ne_of_gt hs')]
  apply avg_le_of _ _ _ _ hs hs'
  nlinarith

lemma step_upper (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (y : Λ → ℤ × ℤ) (b : Λ)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) (hs : 0 < genSchur Λ y p)
    (hs' : 0 < genSchur Λ (Function.update y b ((y b).1, (y b).2 + 1)) p) :
    weylAvgG Λ y F p ≤ weylAvgG Λ (Function.update y b ((y b).1, (y b).2 + 1)) F p := by
  set y' := Function.update y b ((y b).1, (y b).2 + 1) with hy'
  obtain ⟨c, hc⟩ := exists_shift F
  set g : (Λ → Fin d) → ℝ := fun w => if (y b).2 + 1 ≤ ((w b : ℕ) : ℤ) then 1 else 0 with hgdef
  have hvalid : ∀ w : Λ → Fin d, valid y w ↔ valid y' w ∧ ¬ ((y b).2 + 1 ≤ ((w b : ℕ) : ℤ)) := by
    intro w
    unfold valid SatisfiesConstraint
    constructor
    · rintro ⟨hg, hs⟩
      refine ⟨⟨hg, fun c' => ?_⟩, ?_⟩
      · by_cases hc' : c' = b
        · subst hc'
          rw [hy', Function.update_self]
          exact ⟨(hs c').1, by linarith [(hs c').2]⟩
        · rw [hy', Function.update_of_ne hc']; exact hs c'
      · have := (hs b).2
        omega
    · rintro ⟨⟨hg, hs⟩, hb⟩
      refine ⟨hg, fun c' => ?_⟩
      by_cases hc' : c' = b
      · subst hc'
        have := hs c'
        rw [hy', Function.update_self] at this
        simp only at this
        exact ⟨this.1, by omega⟩
      · have := hs c'
        rwa [hy', Function.update_of_ne hc'] at this
  have hfkg := fkg (μ := μw p y') (f := fun w => F w + c) (g := g)
    (fun w => μw_nonneg p hp y' w) (fun w => hc w)
    (fun w => by simp only [hgdef]; split_ifs <;> norm_num)
    (fun w w' hww' => by simp only; linarith [hF w w' hww'])
    (fun w w' hww' => by
      simp only [hgdef]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2
        exact le_trans h1 (by exact_mod_cast hww' b)
      · norm_num
      · exact le_refl _)
    (logsup p hp y')
  have hterm : ∀ w : Λ → Fin d, ∀ t : ℝ, μw p y' w * (t * g w) = μw p y' w * t - μw p y w * t := by
    intro w t
    unfold μw
    simp only [hgdef]
    by_cases h1 : valid y' w
    · by_cases h2 : (y b).2 + 1 ≤ ((w b : ℕ) : ℤ)
      · have h3 : ¬ valid y w := fun h => ((hvalid w).mp h).2 h2
        rw [if_pos h1, if_pos h2, if_neg h3]; ring
      · have h3 : valid y w := (hvalid w).mpr ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2, if_pos h3]; ring
    · have h3 : ¬ valid y w := fun h => h1 ((hvalid w).mp h).1
      rw [if_neg h1, if_neg h3]; ring
  have e1 : ∑ w, μw p y' w * g w = genSchur Λ y' p - genSchur Λ y p := by
    rw [← sum_μ p y', ← sum_μ p y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have := hterm w 1
    rw [one_mul, mul_one, mul_one] at this
    exact this
  have e2 : ∑ w, μw p y' w * ((F w + c) * g w) =
      (genSchurF Λ y' F p + c * genSchur Λ y' p) - (genSchurF Λ y F p + c * genSchur Λ y p) := by
    rw [← sum_μF p y' F c, ← sum_μF p y F c, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    exact hterm w (F w + c)
  rw [sum_μF, e1, sum_μ, e2] at hfkg
  unfold weylAvgG
  rw [if_neg (ne_of_gt hs), if_neg (ne_of_gt hs')]
  apply avg_le_of _ _ _ _ hs hs'
  nlinarith

theorem mono_avg {d : ℕ} (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x x' : Λ → ℤ × ℤ)
    (hle : ConstraintLE x x') (hs : 0 < genSchur Λ x p) (hs' : 0 < genSchur Λ x' p)
    (F : (Λ → Fin d) → ℝ) (hF : MonotoneFilling F) :
    weylAvgG Λ x F p ≤ weylAvgG Λ x' F p := by
  obtain ⟨N, z, hz0, hzN, hzstep, hzpos⟩ := chain Λ p hp x x' hle hs hs'
  have key : ∀ j ≤ N, weylAvgG Λ x F p ≤ weylAvgG Λ (z j) F p := by
    intro j
    induction j with
    | zero => intro _; rw [hz0]
    | succ j ih =>
      intro hj
      refine le_trans (ih (by omega)) ?_
      obtain ⟨b, hb⟩ := hzstep j (by omega)
      rcases hb with hb | hb
      · rw [hb]
        apply step_lower p hp (z j) b F hF (hzpos j (by omega))
        rw [← hb]; exact hzpos (j + 1) hj
      · rw [hb]
        apply step_upper p hp (z j) b F hF (hzpos j (by omega))
        rw [← hb]; exact hzpos (j + 1) hj
  have := key N le_rfl
  rwa [hzN] at this

end S513

namespace S525

open S511 S513

variable {d : ℕ}

def join (Λ ν : Finset Box) (u : (Λ \ ν : Finset Box) → Fin d) (v : ν → Fin d) : Λ → Fin d :=
  fun b => if h : b.1 ∈ ν then v ⟨b.1, h⟩ else u ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, h⟩⟩

lemma restrict_join_mu (Λ ν : Finset Box) (u : (Λ \ ν : Finset Box) → Fin d) (v : ν → Fin d) :
    restrictG Finset.sdiff_subset (join Λ ν u v) = u := by
  funext b
  simp only [restrictG, join]
  rw [dif_neg (Finset.mem_sdiff.mp b.2).2]

lemma restrict_join_nu (Λ ν : Finset Box) (hν : ν ⊆ Λ) (u : (Λ \ ν : Finset Box) → Fin d)
    (v : ν → Fin d) : restrictG hν (join Λ ν u v) = v := by
  funext b
  simp only [restrictG, join]
  rw [dif_pos b.2]

lemma join_restrict (Λ ν : Finset Box) (hν : ν ⊆ Λ) (w : Λ → Fin d) :
    join Λ ν (restrictG Finset.sdiff_subset w) (restrictG hν w) = w := by
  funext b
  simp only [join, restrictG]
  split_ifs <;> rfl

def eqv (Λ ν : Finset Box) (hν : ν ⊆ Λ) :
    (Λ → Fin d) ≃ (((Λ \ ν : Finset Box)) → Fin d) × (ν → Fin d) where
  toFun w := (restrictG Finset.sdiff_subset w, restrictG hν w)
  invFun uv := join Λ ν uv.1 uv.2
  left_inv w := join_restrict Λ ν hν w
  right_inv uv := by
    obtain ⟨u, v⟩ := uv
    simp only [Prod.mk.injEq]
    exact ⟨restrict_join_mu Λ ν u v, restrict_join_nu Λ ν hν u v⟩

lemma mono_join (Λ ν : Finset Box) (hν : ν ⊆ Λ) (p : Fin d → ℝ)
    (u : (Λ \ ν : Finset Box) → Fin d) (v : ν → Fin d) :
    monomialG p (join Λ ν u v) = monomialG p u * monomialG p v := by
  rw [mono_eq_prod, mono_eq_prod, mono_eq_prod]
  set g : Box → ℝ := fun x => if h : x ∈ ν then p (v ⟨x, h⟩) else
    if h' : x ∈ Λ \ ν then p (u ⟨x, h'⟩) else 1 with hg
  have h1 : ∏ b : Λ, p (join Λ ν u v b) = ∏ b : Λ, g b.1 := by
    apply Finset.prod_congr rfl
    intro b _
    simp only [hg, join]
    by_cases hb : b.1 ∈ ν
    · rw [dif_pos hb, dif_pos hb]
    · rw [dif_neg hb, dif_neg hb, dif_pos (Finset.mem_sdiff.mpr ⟨b.2, hb⟩)]
  have h2 : ∏ b : (Λ \ ν : Finset Box), p (u b) = ∏ b : (Λ \ ν : Finset Box), g b.1 := by
    apply Finset.prod_congr rfl
    intro b _
    simp only [hg]
    rw [dif_neg (Finset.mem_sdiff.mp b.2).2, dif_pos b.2]
  have h3 : ∏ b : ν, p (v b) = ∏ b : ν, g b.1 := by
    apply Finset.prod_congr rfl
    intro b _
    simp only [hg]
    rw [dif_pos b.2]
  rw [h1, h2, h3, Finset.prod_coe_sort Λ g, Finset.prod_coe_sort (Λ \ ν) g,
    Finset.prod_coe_sort ν g, ← Finset.prod_union Finset.sdiff_disjoint,
    Finset.sdiff_union_of_subset hν]

/-- The induced constraint, unfolded. -/
lemma sat_induced_iff (Λ ν : Finset Box) (u : (Λ \ ν : Finset Box) → Fin d) (v : ν → Fin d) :
    SatisfiesConstraint (inducedConstraint ν u) v ↔ ∀ b : ν,
      (∀ h : (b.1.1, b.1.2 - 1) ∈ Λ \ ν, ((u ⟨_, h⟩ : ℕ) : ℤ) ≤ ((v b : ℕ) : ℤ)) ∧
      (∀ h : (b.1.1 - 1, b.1.2) ∈ Λ \ ν, ((u ⟨_, h⟩ : ℕ) : ℤ) + 1 ≤ ((v b : ℕ) : ℤ)) ∧
      (∀ h : (b.1.1, b.1.2 + 1) ∈ Λ \ ν, ((v b : ℕ) : ℤ) ≤ ((u ⟨_, h⟩ : ℕ) : ℤ)) ∧
      (∀ h : (b.1.1 + 1, b.1.2) ∈ Λ \ ν, ((v b : ℕ) : ℤ) ≤ ((u ⟨_, h⟩ : ℕ) : ℤ) - 1) := by
  unfold SatisfiesConstraint inducedConstraint
  apply forall_congr'
  intro b
  have hv0 : (0 : ℤ) ≤ ((v b : ℕ) : ℤ) := by positivity
  have hv1 : ((v b : ℕ) : ℤ) ≤ (d : ℤ) - 1 := by have := (v b).isLt; omega
  simp only [max_le_iff, le_min_iff]
  by_cases hl : (b.1.1, b.1.2 - 1) ∈ Λ \ ν <;> by_cases ha : (b.1.1 - 1, b.1.2) ∈ Λ \ ν <;>
    by_cases hr : (b.1.1, b.1.2 + 1) ∈ Λ \ ν <;> by_cases hb : (b.1.1 + 1, b.1.2) ∈ Λ \ ν <;>
    simp only [lookupG, hl, ha, hr, hb, dif_pos, dif_neg, not_false_eq_true, Option.getD_some,
      Option.getD_none, Option.map_some, Option.map_none, IsEmpty.forall_iff, forall_true_left,
      true_and, and_true, hv0, hv1] <;> tauto

lemma valid_join_iff (Λ ν : Finset Box) (hν : ν ⊆ Λ) (u : (Λ \ ν : Finset Box) → Fin d)
    (v : ν → Fin d) :
    (IsGWT Λ (join Λ ν u v) ∧ SatisfiesConstraint (trivialConstraint d Λ) (join Λ ν u v)) ↔
      (IsGWT (Λ \ ν) u ∧ IsGWT ν v ∧ SatisfiesConstraint (inducedConstraint ν u) v) := by
  have hjm : ∀ (x : Box) (hx : x ∈ Λ \ ν),
      join Λ ν u v ⟨x, (Finset.mem_sdiff.mp hx).1⟩ = u ⟨x, hx⟩ := by
    intro x hx
    simp only [join]
    rw [dif_neg (Finset.mem_sdiff.mp hx).2]
  have hjn : ∀ (x : Box) (hx : x ∈ ν), join Λ ν u v ⟨x, hν hx⟩ = v ⟨x, hx⟩ := by
    intro x hx
    simp only [join]
    rw [dif_pos hx]
  rw [sat_induced_iff]
  constructor
  · rintro ⟨⟨hrow, hcol⟩, _⟩
    refine ⟨⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩, ⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩,
      fun b => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · have := hrow ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ h1 h2
      rwa [hjm a.1 a.2, hjm b.1 b.2] at this
    · have := hcol ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ h1 h2
      rwa [hjm a.1 a.2, hjm b.1 b.2] at this
    · have := hrow ⟨a.1, hν a.2⟩ ⟨b.1, hν b.2⟩ h1 h2
      rwa [hjn a.1 a.2, hjn b.1 b.2] at this
    · have := hcol ⟨a.1, hν a.2⟩ ⟨b.1, hν b.2⟩ h1 h2
      rwa [hjn a.1 a.2, hjn b.1 b.2] at this
    · have := hrow ⟨_, (Finset.mem_sdiff.mp h).1⟩ ⟨b.1, hν b.2⟩ rfl (by simp)
      rw [hjm _ h, hjn b.1 b.2] at this
      exact_mod_cast this
    · have := hcol ⟨_, (Finset.mem_sdiff.mp h).1⟩ ⟨b.1, hν b.2⟩ rfl (by simp)
      rw [hjm _ h, hjn b.1 b.2] at this
      have : ((u ⟨_, h⟩ : ℕ) : ℤ) < ((v b : ℕ) : ℤ) := by exact_mod_cast this
      omega
    · have := hrow ⟨b.1, hν b.2⟩ ⟨_, (Finset.mem_sdiff.mp h).1⟩ rfl rfl
      rw [hjm _ h, hjn b.1 b.2] at this
      exact_mod_cast this
    · have := hcol ⟨b.1, hν b.2⟩ ⟨_, (Finset.mem_sdiff.mp h).1⟩ rfl rfl
      rw [hjm _ h, hjn b.1 b.2] at this
      have : ((v b : ℕ) : ℤ) < ((u ⟨_, h⟩ : ℕ) : ℤ) := by exact_mod_cast this
      omega
  · rintro ⟨⟨hrowu, hcolu⟩, ⟨hrowv, hcolv⟩, hsat⟩
    refine ⟨⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩, fun b => ⟨?_, ?_⟩⟩
    · by_cases ha : a.1 ∈ ν <;> by_cases hb : b.1 ∈ ν
      · have := hrowv ⟨a.1, ha⟩ ⟨b.1, hb⟩ h1 h2
        rw [← hjn a.1 ha, ← hjn b.1 hb] at this
        exact this
      · -- a ∈ ν, b ∈ μ : right neighbour of a
        have hbm : b.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨b.2, hb⟩
        have hbeq : b.1 = (a.1.1, a.1.2 + 1) := Prod.ext h1.symm h2
        have := (hsat ⟨a.1, ha⟩).2.2.1 (hbeq ▸ hbm)
        have e1 : join Λ ν u v a = v ⟨a.1, ha⟩ := hjn a.1 ha
        have e2 : join Λ ν u v b = u ⟨b.1, hbm⟩ := hjm b.1 hbm
        rw [e1, e2]
        have e3 : u ⟨(a.1.1, a.1.2 + 1), hbeq ▸ hbm⟩ = u ⟨b.1, hbm⟩ := by
          congr 1; exact Subtype.ext hbeq.symm
        rw [e3] at this
        exact_mod_cast this
      · -- a ∈ μ, b ∈ ν : left neighbour of b
        have ham : a.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨a.2, ha⟩
        have haeq : a.1 = (b.1.1, b.1.2 - 1) := Prod.ext h1 (by omega)
        have := (hsat ⟨b.1, hb⟩).1 (haeq ▸ ham)
        have e1 : join Λ ν u v b = v ⟨b.1, hb⟩ := hjn b.1 hb
        have e2 : join Λ ν u v a = u ⟨a.1, ham⟩ := hjm a.1 ham
        rw [e1, e2]
        have e3 : u ⟨(b.1.1, b.1.2 - 1), haeq ▸ ham⟩ = u ⟨a.1, ham⟩ := by
          congr 1; exact Subtype.ext haeq.symm
        rw [e3] at this
        exact_mod_cast this
      · have ham : a.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨a.2, ha⟩
        have hbm : b.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨b.2, hb⟩
        have := hrowu ⟨a.1, ham⟩ ⟨b.1, hbm⟩ h1 h2
        rw [← hjm a.1 ham, ← hjm b.1 hbm] at this
        exact this
    · by_cases ha : a.1 ∈ ν <;> by_cases hb : b.1 ∈ ν
      · have := hcolv ⟨a.1, ha⟩ ⟨b.1, hb⟩ h1 h2
        rw [← hjn a.1 ha, ← hjn b.1 hb] at this
        exact this
      · have hbm : b.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨b.2, hb⟩
        have hbeq : b.1 = (a.1.1 + 1, a.1.2) := Prod.ext h2 h1.symm
        have := (hsat ⟨a.1, ha⟩).2.2.2 (hbeq ▸ hbm)
        have e1 : join Λ ν u v a = v ⟨a.1, ha⟩ := hjn a.1 ha
        have e2 : join Λ ν u v b = u ⟨b.1, hbm⟩ := hjm b.1 hbm
        rw [e1, e2]
        have e3 : u ⟨(a.1.1 + 1, a.1.2), hbeq ▸ hbm⟩ = u ⟨b.1, hbm⟩ := by
          congr 1; exact Subtype.ext hbeq.symm
        rw [e3] at this
        rw [Fin.lt_def]
        omega
      · have ham : a.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨a.2, ha⟩
        have haeq : a.1 = (b.1.1 - 1, b.1.2) := Prod.ext (by omega) h1
        have := (hsat ⟨b.1, hb⟩).2.1 (haeq ▸ ham)
        have e1 : join Λ ν u v b = v ⟨b.1, hb⟩ := hjn b.1 hb
        have e2 : join Λ ν u v a = u ⟨a.1, ham⟩ := hjm a.1 ham
        rw [e1, e2]
        have e3 : u ⟨(b.1.1 - 1, b.1.2), haeq ▸ ham⟩ = u ⟨a.1, ham⟩ := by
          congr 1; exact Subtype.ext haeq.symm
        rw [e3] at this
        rw [Fin.lt_def]
        omega
      · have ham : a.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨a.2, ha⟩
        have hbm : b.1 ∈ Λ \ ν := Finset.mem_sdiff.mpr ⟨b.2, hb⟩
        have := hcolu ⟨a.1, ham⟩ ⟨b.1, hbm⟩ h1 h2
        rw [← hjm a.1 ham, ← hjm b.1 hbm] at this
        exact this
    · simp only [trivialConstraint]; positivity
    · simp only [trivialConstraint]; have := (join Λ ν u v b).isLt; omega

end S525

namespace S525

open S511 S513

variable {d : ℕ}

lemma sum_decomp (Λ ν : Finset Box) (hν : ν ⊆ Λ) (p : Fin d → ℝ)
    (G : (ν → Fin d) → ℝ) (H : ((Λ \ ν : Finset Box) → Fin d) → ℝ) :
    ∑ w : Λ → Fin d, (if IsGWT Λ w ∧ SatisfiesConstraint (trivialConstraint d Λ) w then
        G (restrictG hν w) * H (restrictG Finset.sdiff_subset w) * monomialG p w else 0) =
      ∑ u : (Λ \ ν : Finset Box) → Fin d, (if IsGWT (Λ \ ν) u then
        H u * monomialG p u * genSchurF ν (inducedConstraint ν u) G p else 0) := by
  rw [Fintype.sum_equiv (eqv Λ ν hν) _ (fun uv => (if IsGWT Λ (join Λ ν uv.1 uv.2) ∧
      SatisfiesConstraint (trivialConstraint d Λ) (join Λ ν uv.1 uv.2) then
        G (restrictG hν (join Λ ν uv.1 uv.2)) *
          H (restrictG Finset.sdiff_subset (join Λ ν uv.1 uv.2)) *
            monomialG p (join Λ ν uv.1 uv.2) else 0))
    (fun w => by simp only [eqv, Equiv.coe_fn_mk, join_restrict])]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [restrict_join_mu, restrict_join_nu, mono_join Λ ν hν]
  unfold genSchurF
  by_cases hu : IsGWT (Λ \ ν) u
  · rw [if_pos hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : IsGWT ν v ∧ SatisfiesConstraint (inducedConstraint ν u) v
    · rw [if_pos ((valid_join_iff Λ ν hν u v).mpr ⟨hu, hv⟩), if_pos hv]
      ring
    · rw [if_neg (fun h => hv ((valid_join_iff Λ ν hν u v).mp h).2), if_neg hv, mul_zero]
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (fun h => hu ((valid_join_iff Λ ν hν u v).mp h).1)]

lemma induced_mono (Λ ν : Finset Box) (u1 u2 : (Λ \ ν : Finset Box) → Fin d)
    (h : ∀ b, u1 b ≤ u2 b) : ConstraintLE (inducedConstraint ν u1) (inducedConstraint ν u2) := by
  intro b
  have hl : ∀ x : Box, ((lookupG u1 x).getD 0) ≤ ((lookupG u2 x).getD 0) := by
    intro x
    by_cases hx : x ∈ Λ \ ν
    · simp only [lookupG, hx, dif_pos, Option.getD_some]
      exact_mod_cast h ⟨x, hx⟩
    · simp [lookupG, hx]
  have hl1 : ∀ x : Box, (((lookupG u1 x).map (· + 1)).getD 0) ≤
      (((lookupG u2 x).map (· + 1)).getD 0) := by
    intro x
    by_cases hx : x ∈ Λ \ ν
    · simp only [lookupG, hx, dif_pos, Option.map_some, Option.getD_some]
      have : ((u1 ⟨x, hx⟩ : ℕ) : ℤ) ≤ ((u2 ⟨x, hx⟩ : ℕ) : ℤ) := by exact_mod_cast h ⟨x, hx⟩
      omega
    · simp [lookupG, hx]
  have hu : ∀ x : Box, ((lookupG u1 x).getD ((d : ℤ) - 1)) ≤ ((lookupG u2 x).getD ((d : ℤ) - 1)) := by
    intro x
    by_cases hx : x ∈ Λ \ ν
    · simp only [lookupG, hx, dif_pos, Option.getD_some]
      exact_mod_cast h ⟨x, hx⟩
    · simp [lookupG, hx]
  have hu1 : ∀ x : Box, (((lookupG u1 x).map (· - 1)).getD ((d : ℤ) - 1)) ≤
      (((lookupG u2 x).map (· - 1)).getD ((d : ℤ) - 1)) := by
    intro x
    by_cases hx : x ∈ Λ \ ν
    · simp only [lookupG, hx, dif_pos, Option.map_some, Option.getD_some]
      have : ((u1 ⟨x, hx⟩ : ℕ) : ℤ) ≤ ((u2 ⟨x, hx⟩ : ℕ) : ℤ) := by exact_mod_cast h ⟨x, hx⟩
      omega
    · simp [lookupG, hx]
  unfold inducedConstraint
  exact ⟨max_le_max (hl _) (hl1 _), min_le_min (hu _) (hu1 _)⟩

lemma S_zero_of (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Λ → ℤ × ℤ)
    (G : (Λ → Fin d) → ℝ) (h : genSchur Λ x p = 0) : genSchurF Λ x G p = 0 := by
  rw [genSchur_eq] at h
  have hnn : ∀ w ∈ (Finset.univ : Finset (Λ → Fin d)),
      0 ≤ (if IsGWT Λ w ∧ SatisfiesConstraint x w then monomialG p w else 0) := by
    intro w _
    split_ifs
    · exact mono_nonneg p hp w
    · exact le_refl 0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
  unfold genSchurF
  apply Finset.sum_eq_zero
  intro w _
  have := hz w (Finset.mem_univ w)
  split_ifs at this ⊢ with hw
  · rw [this, mul_zero]
  · rfl

lemma S_eq_avg (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Λ → ℤ × ℤ)
    (G : (Λ → Fin d) → ℝ) : genSchurF Λ x G p = weylAvgG Λ x G p * genSchur Λ x p := by
  unfold weylAvgG
  split_ifs with h
  · rw [zero_mul]; exact S_zero_of Λ p hp x G h
  · rw [div_mul_cancel₀ _ h]

lemma genSchur_nonneg (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Λ → ℤ × ℤ) :
    0 ≤ genSchur Λ x p := by
  rw [genSchur_eq]
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact mono_nonneg p hp w
  · exact le_refl 0

lemma avg_nonneg (Λ : Finset Box) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Λ → ℤ × ℤ)
    (G : (Λ → Fin d) → ℝ) (hG : ∀ w, 0 ≤ G w) : 0 ≤ weylAvgG Λ x G p := by
  unfold weylAvgG
  split_ifs
  · exact le_refl 0
  · apply div_nonneg
    · unfold genSchurF
      apply Finset.sum_nonneg
      intro w _
      split_ifs
      · exact mul_nonneg (hG w) (mono_nonneg p hp w)
      · exact le_refl 0
    · exact genSchur_nonneg Λ p hp x

lemma avg_neg (Λ : Finset Box) (p : Fin d → ℝ) (x : Λ → ℤ × ℤ) (G : (Λ → Fin d) → ℝ) :
    weylAvgG Λ x (fun w => -G w) p = -weylAvgG Λ x G p := by
  unfold weylAvgG genSchurF
  split_ifs
  · simp
  · rw [← neg_div]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring

end S525

open S511 S513 S525 in
theorem solution {d : ℕ} (Λ ν : Finset Box) (hν : ν ⊆ Λ) (p : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (F : (Λ → Fin d) → ℝ) (Fν : (ν → Fin d) → ℝ)
    (Fμ : ((Λ \ ν : Finset Box) → Fin d) → ℝ) (hF0 : ∀ w, 0 ≤ F w) (hFν0 : ∀ w, 0 ≤ Fν w)
    (hFμ0 : ∀ w, 0 ≤ Fμ w)
    (hsplit : ∀ w, F w = Fν (restrictG hν w) * Fμ (restrictG Finset.sdiff_subset w))
    (lw hw : Λ → Fin d) (hlw : IsLowestGWT Λ lw) (hhw : IsHighestGWT Λ hw) :
    let xmin := inducedConstraint ν (restrictG Finset.sdiff_subset lw : (Λ \ ν : Finset Box) → Fin d)
    let xmax := inducedConstraint ν (restrictG Finset.sdiff_subset hw : (Λ \ ν : Finset Box) → Fin d)
    let avgμ := weylAvgG Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p
    let avg := weylAvgG Λ (trivialConstraint d Λ) F p
    (MonotoneFilling Fν →
        weylAvgG ν xmin Fν p * avgμ ≤ avg ∧
          (0 < genSchur ν xmax p → avg ≤ weylAvgG ν xmax Fν p * avgμ)) ∧
      (AntitoneFilling Fν →
        (0 < genSchur ν xmin p → avg ≤ weylAvgG ν xmin Fν p * avgμ) ∧
          weylAvgG ν xmax Fν p * avgμ ≤ avg) := by
  intro xmin xmax avgμ avg
  -- decompositions
  have hZ : genSchur Λ (trivialConstraint d Λ) p = ∑ u : (Λ \ ν : Finset Box) → Fin d,
      (if IsGWT (Λ \ ν) u then 1 * monomialG p u * genSchur ν (inducedConstraint ν u) p else 0) := by
    have h := sum_decomp Λ ν hν p (fun _ => 1) (fun _ => 1)
    have e : ∀ u : (Λ \ ν : Finset Box) → Fin d,
        genSchurF ν (inducedConstraint ν u) (fun _ => (1 : ℝ)) p =
          genSchur ν (inducedConstraint ν u) p := fun u => rfl
    simp only [e] at h
    rw [← h, genSchur_eq]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring
  have hAμ : genSchurF Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p =
      ∑ u : (Λ \ ν : Finset Box) → Fin d,
        (if IsGWT (Λ \ ν) u then Fμ u * monomialG p u * genSchur ν (inducedConstraint ν u) p
          else 0) := by
    have h := sum_decomp Λ ν hν p (fun _ => 1) Fμ
    have e : ∀ u : (Λ \ ν : Finset Box) → Fin d,
        genSchurF ν (inducedConstraint ν u) (fun _ => (1 : ℝ)) p =
          genSchur ν (inducedConstraint ν u) p := fun u => rfl
    simp only [e] at h
    rw [← h]
    unfold genSchurF
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring
  have hA : genSchurF Λ (trivialConstraint d Λ) F p =
      ∑ u : (Λ \ ν : Finset Box) → Fin d,
        (if IsGWT (Λ \ ν) u then Fμ u * monomialG p u * genSchurF ν (inducedConstraint ν u) Fν p
          else 0) := by
    rw [← sum_decomp Λ ν hν p Fν Fμ]
    unfold genSchurF
    apply Finset.sum_congr rfl
    intro w _
    rw [hsplit w]
  -- bounds on u
  have hbounds : ∀ u : (Λ \ ν : Finset Box) → Fin d, IsGWT (Λ \ ν) u →
      0 < genSchur ν (inducedConstraint ν u) p →
      ConstraintLE xmin (inducedConstraint ν u) ∧ ConstraintLE (inducedConstraint ν u) xmax := by
    intro u hu hs
    obtain ⟨v, hv1, hv2, _⟩ := (pos_iff p hp _).mp hs
    have hval := (valid_join_iff Λ ν hν u v).mpr ⟨hu, hv1, hv2⟩
    have hlo : ∀ b, (restrictG Finset.sdiff_subset lw : (Λ \ ν : Finset Box) → Fin d) b ≤ u b := by
      intro b
      have := hlw.2 _ hval.1 ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
      have e : join Λ ν u v ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ = u b := by
        simp only [join]; rw [dif_neg (Finset.mem_sdiff.mp b.2).2]
      rw [e] at this
      exact this
    have hhi : ∀ b, u b ≤ (restrictG Finset.sdiff_subset hw : (Λ \ ν : Finset Box) → Fin d) b := by
      intro b
      have := hhw.2 _ hval.1 ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
      have e : join Λ ν u v ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ = u b := by
        simp only [join]; rw [dif_neg (Finset.mem_sdiff.mp b.2).2]
      rw [e] at this
      exact this
    exact ⟨induced_mono Λ ν _ _ hlo, induced_mono Λ ν _ _ hhi⟩
  -- the two comparison principles
  have hlow : ∀ c : ℝ, (∀ u : (Λ \ ν : Finset Box) → Fin d, IsGWT (Λ \ ν) u →
      c * genSchur ν (inducedConstraint ν u) p ≤ genSchurF ν (inducedConstraint ν u) Fν p) →
      c * avgμ ≤ avg := by
    intro c hc
    have hsum : c * genSchurF Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p
        ≤ genSchurF Λ (trivialConstraint d Λ) F p := by
      rw [hAμ, hA, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs with hu
      · have := hc u hu
        have hm : 0 ≤ Fμ u * monomialG p u := mul_nonneg (hFμ0 u) (mono_nonneg p hp u)
        nlinarith
      · rw [mul_zero]
    show c * weylAvgG Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p ≤
      weylAvgG Λ (trivialConstraint d Λ) F p
    unfold weylAvgG
    split_ifs with hz
    · rw [mul_zero]
    · have hzpos : 0 < genSchur Λ (trivialConstraint d Λ) p :=
        lt_of_le_of_ne (genSchur_nonneg Λ p hp _) (Ne.symm hz)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum hzpos.le
  have hup : ∀ c : ℝ, (∀ u : (Λ \ ν : Finset Box) → Fin d, IsGWT (Λ \ ν) u →
      genSchurF ν (inducedConstraint ν u) Fν p ≤ c * genSchur ν (inducedConstraint ν u) p) →
      avg ≤ c * avgμ := by
    intro c hc
    have hsum : genSchurF Λ (trivialConstraint d Λ) F p ≤
        c * genSchurF Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p := by
      rw [hAμ, hA, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs with hu
      · have := hc u hu
        have hm : 0 ≤ Fμ u * monomialG p u := mul_nonneg (hFμ0 u) (mono_nonneg p hp u)
        nlinarith
      · rw [mul_zero]
    show weylAvgG Λ (trivialConstraint d Λ) F p ≤
      c * weylAvgG Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p
    unfold weylAvgG
    split_ifs with hz
    · rw [mul_zero]
    · have hzpos : 0 < genSchur Λ (trivialConstraint d Λ) p :=
        lt_of_le_of_ne (genSchur_nonneg Λ p hp _) (Ne.symm hz)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum hzpos.le
  have hSeq : ∀ u : (Λ \ ν : Finset Box) → Fin d,
      genSchurF ν (inducedConstraint ν u) Fν p =
        weylAvgG ν (inducedConstraint ν u) Fν p * genSchur ν (inducedConstraint ν u) p :=
    fun u => S_eq_avg ν p hp _ Fν
  have hsnn : ∀ u : (Λ \ ν : Finset Box) → Fin d, 0 ≤ genSchur ν (inducedConstraint ν u) p :=
    fun u => genSchur_nonneg ν p hp _
  refine ⟨fun hmono => ⟨?_, fun hpos => ?_⟩, fun hanti => ⟨fun hpos => ?_, ?_⟩⟩
  · -- monotone, lower bound
    apply hlow
    intro u hu
    rw [hSeq u]
    rcases lt_or_eq_of_le (hsnn u) with hs | hs
    · apply mul_le_mul_of_nonneg_right _ hs.le
      by_cases hmin : genSchur ν xmin p = 0
      · have : weylAvgG ν xmin Fν p = 0 := by unfold weylAvgG; rw [if_pos hmin]
        rw [this]; exact avg_nonneg ν p hp _ Fν hFν0
      · have hminpos : 0 < genSchur ν xmin p := lt_of_le_of_ne (genSchur_nonneg ν p hp _) (Ne.symm hmin)
        exact mono_avg ν p hp xmin _ (hbounds u hu hs).1 hminpos hs Fν hmono
    · rw [← hs]; simp
  · -- monotone, upper bound
    apply hup
    intro u hu
    rw [hSeq u]
    rcases lt_or_eq_of_le (hsnn u) with hs | hs
    · apply mul_le_mul_of_nonneg_right _ hs.le
      exact mono_avg ν p hp _ xmax (hbounds u hu hs).2 hs hpos Fν hmono
    · rw [← hs]; simp
  · -- antitone, upper bound
    have hmono' : MonotoneFilling (fun v => -Fν v) := fun w w' h => neg_le_neg (hanti w w' h)
    apply hup
    intro u hu
    rw [hSeq u]
    rcases lt_or_eq_of_le (hsnn u) with hs | hs
    · apply mul_le_mul_of_nonneg_right _ hs.le
      have := mono_avg ν p hp xmin _ (hbounds u hu hs).1 hpos hs _ hmono'
      rw [avg_neg, avg_neg] at this
      linarith
    · rw [← hs]; simp
  · -- antitone, lower bound
    have hmono' : MonotoneFilling (fun v => -Fν v) := fun w w' h => neg_le_neg (hanti w w' h)
    apply hlow
    intro u hu
    rw [hSeq u]
    rcases lt_or_eq_of_le (hsnn u) with hs | hs
    · apply mul_le_mul_of_nonneg_right _ hs.le
      by_cases hmax : genSchur ν xmax p = 0
      · have : weylAvgG ν xmax Fν p = 0 := by unfold weylAvgG; rw [if_pos hmax]
        rw [this]; exact avg_nonneg ν p hp _ Fν hFν0
      · have hmaxpos : 0 < genSchur ν xmax p :=
          lt_of_le_of_ne (genSchur_nonneg ν p hp _) (Ne.symm hmax)
        have := mono_avg ν p hp _ xmax (hbounds u hu hs).2 hs hmaxpos _ hmono'
        rw [avg_neg, avg_neg] at this
        linarith
    · rw [← hs]; simp
