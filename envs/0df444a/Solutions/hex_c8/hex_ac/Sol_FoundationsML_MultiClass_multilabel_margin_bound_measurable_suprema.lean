-- Prove2me | solution 1 for FoundationsML.MultiClass.multilabel_margin_bound_measurable_suprema
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:40:00.510261+00:00
-- url     : https://prove2.me/submissions/f6c4132a-816b-4ae7-a991-0cebc543e48b

import Mathlib
import Theorems.hex_c7.hex_54.Thm_FoundationsML_MultiClass_multilabel_margin_loss_rademacher_le_proj1
import Theorems.hex_90.hex_3a.Thm_FoundationsML_MultiClass_rademacher_bound_measurable_suprema

open MeasureTheory FoundationsML.MultiClass

namespace ML2

lemma mlf_mem (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : MarginLossFunction ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · constructor
    · have : t / ρ ≤ 1 := (div_le_one hρ).2 h2
      linarith
    · have : 0 < t / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma mlf_lip (ρ : ℝ) (hρ : 0 < ρ) (s t : ℝ) :
    |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t| := by
  -- Φρ = clamp(1 - x/ρ, 0, 1)
  have key : ∀ x, MarginLossFunction ρ x = max 0 (min 1 (1 - x / ρ)) := by
    intro x
    unfold MarginLossFunction
    split_ifs with h1 h2
    · have : x / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
      rw [min_eq_left (by linarith)]
      simp
    · have h3 : x / ρ ≤ 1 := (div_le_one hρ).2 h2
      have h4 : 0 < x / ρ := div_pos (lt_of_not_ge h1) hρ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · have h3 : 1 < x / ρ := (one_lt_div hρ).2 (lt_of_not_ge h2)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [key, key]
  have h1 : |max 0 (min 1 (1 - s / ρ)) - max 0 (min 1 (1 - t / ρ))| ≤
      |(1 - s / ρ) - (1 - t / ρ)| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_min_sub_min_le_max (1:ℝ) (1 - s / ρ) 1 (1 - t / ρ)
    simpa using this
  calc _ ≤ |(1 - s / ρ) - (1 - t / ρ)| := h1
    _ = (1 / ρ) * |s - t| := by
      rw [show (1 - s / ρ) - (1 - t / ρ) = (t - s) / ρ by ring, abs_div, abs_of_pos hρ,
        abs_sub_comm]
      ring

lemma mlf_measurable (ρ : ℝ) (hρ : 0 < ρ) : Measurable (MarginLossFunction ρ) := by
  have : LipschitzWith (Real.toNNReal (1 / ρ)) (MarginLossFunction ρ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact mlf_lip ρ hρ s t
  exact this.continuous.measurable

lemma sgn_sum_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) =
      ∑ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) :=
    (Fintype.sum_bijective (fun σ j => !σ j)
      (Function.Involutive.bijective fun σ => funext fun j => Bool.not_not _) _ _
      fun _ => rfl).symm
  have h2 : ∀ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) =
      -(if σ i then (1 : ℝ) else -1) := by
    intro σ; cases hσ : σ i <;> simp [hσ]
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- the empirical Rademacher average of a nonempty bounded family is nonnegative -/
lemma rad_avg_nonneg {P : Type*} {m : ℕ} (Θ : Set P) (hne : Θ.Nonempty) (a : P → Fin m → ℝ)
    (C : ℝ) (hC : ∀ p ∈ Θ, ∀ i, |a p i| ≤ C) :
    0 ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
  obtain ⟨p0, hp0⟩ := hne
  apply mul_nonneg (by positivity)
  have hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun p => (1 / (m : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
    intro σ
    refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, C, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have := hC p hp i
    split_ifs
    · linarith [le_abs_self (a p i)]
    · linarith [neg_abs_le (a p i)]
  calc (0 : ℝ) = ∑ σ : Fin m → Bool, (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * a p0 i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sgn_sum_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => le_csSup (hbdd σ) ⟨p0, hp0, rfl⟩

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma erc_abs_le {Z : Type*} {m : ℕ} (hm : 0 < m) (G : Set (Z → ℝ)) (hne : G.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hM : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    |EmpiricalRademacherComplexity G S| ≤ M := by
  obtain ⟨g0, hg0⟩ := hne
  have hF : ∀ σ : Fin m → Bool, ∀ g ∈ G,
      |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)| ≤ M := by
    intro σ g hg
    apply avg_abs_le hm
    intro i
    rw [abs_mul]
    have : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul]; exact hM g hg i
  have hsup : ∀ σ : Fin m → Bool, |sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)| ≤ M := by
    intro σ
    have hbdd : BddAbove ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) :=
      ⟨M, by rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg)⟩
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (hF σ g0 hg0)).1]) (le_csSup hbdd ⟨g0, hg0, rfl⟩)
    · exact csSup_le ⟨_, g0, hg0, rfl⟩ (by
        rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg))
  unfold EmpiricalRademacherComplexity
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hsup (fun _ => true))
  calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hsup σ)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp

end ML2

open ML2 in
theorem solution
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 1 ≤ k) (f : X → Fin k → Bool) (hf : ∀ l, Measurable (fun x => f x l))
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ l : Fin k, Measurable (fun x => h (x, l)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΦ : Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, (1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l)) ∂D) -
      (1 / (m : ℝ)) * ∑ i, (1 / (k : ℝ)) * ∑ l,
        MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l))) '' H)))
    (hghost : Measurable (fun Z : (Fin m → X) × (Fin m → X) => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i,
        ((1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f (Z.2 i) l then (1 : ℝ) else -1) * h (Z.2 i, l)) -
         (1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f (Z.1 i) l then (1 : ℝ) else -1) * h (Z.1 i, l))))
        '' H)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l))))
        '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H,
        (∫ x, (1 / (k : ℝ)) * ∑ l, (if (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0
          then (1 : ℝ) else 0) ∂D) ≤
        (1 / (m : ℝ)) * ∑ i, (1 / (k : ℝ)) * ∑ l,
          MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l)) +
        (2 / ρ) * RademacherComplexity D (Proj1 H) m +
        Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  classical
  rcases H.eq_empty_or_nonempty with hHe | ⟨h0, hh0⟩
  · have : {S : Fin m → X | ∀ h ∈ H,
        (∫ x, (1 / (k : ℝ)) * ∑ l, (if (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0
          then (1 : ℝ) else 0) ∂D) ≤
        (1 / (m : ℝ)) * ∑ i, (1 / (k : ℝ)) * ∑ l,
          MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l)) +
        (2 / ρ) * RademacherComplexity D (Proj1 H) m +
        Real.sqrt (Real.log (1 / δ) / (2 * m))} = Set.univ := by
      ext S; simp [hHe]
    rw [this, measure_univ]; simp; linarith
  obtain ⟨M, hM⟩ := hHb
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set Lf : (X × Fin k → ℝ) → X → ℝ := fun h x => (1 / (k : ℝ)) *
    ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l)) with hLf
  set G : Set (X → ℝ) := {g : X → ℝ | ∃ h ∈ H, g = fun x => (1 / (k : ℝ)) *
    ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l))} with hGdef
  have hGimg : G = Lf '' H := by
    ext g; simp only [hGdef, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  have hLb : ∀ h x, Lf h x ∈ Set.Icc (0 : ℝ) 1 := by
    intro h x
    simp only [hLf]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => (mlf_mem ρ hρ _).1)
    · calc (1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l))
          ≤ (1 / (k : ℝ)) * ∑ _l : Fin k, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (mlf_mem ρ hρ _).2) (by positivity)
        _ = 1 := by simp; field_simp
  have hsgnm : ∀ l, Measurable (fun x => (if f x l then (1 : ℝ) else -1)) := fun l =>
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp (hf l)
  have hprodm : ∀ h ∈ H, ∀ l, Measurable (fun x => (if f x l then (1 : ℝ) else -1) * h (x, l)) :=
    fun h hh l => (hsgnm l).mul (hHmeas h hh l)
  have hLm : ∀ h ∈ H, Measurable (Lf h) := fun h hh =>
    (Finset.measurable_sum _ fun l _ => (mlf_measurable ρ hρ).comp (hprodm h hh l)).const_mul _
  have hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨h, hh, rfl⟩ z; exact hLb h z
  have hGm : ∀ g ∈ G, Measurable g := by
    rintro _ ⟨h, hh, rfl⟩; exact hLm h hh
  have hΦ' : Measurable (fun S : Fin m → X =>
      sSup ((fun g : X → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G)) := by
    convert hΦ using 3 with S
    rw [hGimg, Set.image_image]
  have hghost' : Measurable (fun W : (Fin m → X) × (Fin m → X) =>
      sSup ((fun g : X → ℝ => (1 / (m : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)) := by
    convert hghost using 3 with W
    rw [hGimg, Set.image_image]
  have hrad' : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X =>
      sSup ((fun g : X → ℝ => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)) := by
    intro σ
    convert hrad σ using 3 with S
    rw [hGimg, Set.image_image]
  have hprob := rademacher_bound_measurable_suprema D G hGb hGm m hm hΦ' hghost' hrad' δ hδ hδ1
  -- expected Rademacher comparison
  have hP1ne : (Proj1 H).Nonempty := ⟨_, h0, hh0, ⟨0, by omega⟩, rfl⟩
  have hRG : RademacherComplexity D G m ≤ (1 / ρ) * RademacherComplexity D (Proj1 H) m := by
    unfold RademacherComplexity
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall fun S => ?_
      unfold EmpiricalRademacherComplexity
      exact rad_avg_nonneg G ⟨_, h0, hh0, rfl⟩ (fun g i => g (S i)) 1 (by
        rintro _ ⟨h, hh, rfl⟩ i
        have := hLb h (S i)
        rw [abs_le]; constructor <;> linarith [this.1, this.2])
    · apply Integrable.const_mul
      refine Integrable.of_bound hHsup.aestronglyMeasurable M (Filter.Eventually.of_forall fun S => ?_)
      rw [Real.norm_eq_abs]
      refine erc_abs_le hm _ hP1ne S M ?_
      rintro _ ⟨h, hh, y, rfl⟩ i
      exact hM h hh _
    · exact Filter.Eventually.of_forall fun S =>
        multilabel_margin_loss_rademacher_le_proj1 k hk H ⟨M, hM⟩ f ρ hρ m S
  refine hprob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  simp only [Set.mem_setOf_eq] at hS
  have h1 := hS _ ⟨h, hh, rfl⟩
  have hrisk : (∫ x, (1 / (k : ℝ)) * ∑ l, (if (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0
      then (1 : ℝ) else 0) ∂D) ≤ ∫ x, Lf h x ∂D := by
    have hind : ∀ x, (1 / (k : ℝ)) * ∑ l, (if (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0
        then (1 : ℝ) else 0) ≤ Lf h x := by
      intro x
      simp only [hLf]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hu : (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0
      · rw [if_pos hu]; unfold MarginLossFunction; rw [if_pos hu]
      · rw [if_neg hu]; exact (mlf_mem ρ hρ _).1
    have hindm : Measurable (fun x => (1 / (k : ℝ)) * ∑ l,
        (if (if f x l then (1 : ℝ) else -1) * h (x, l) ≤ 0 then (1 : ℝ) else 0)) :=
      (Finset.measurable_sum _ fun l _ =>
        Measurable.ite (measurableSet_le (hprodm h hh l) measurable_const)
          measurable_const measurable_const).const_mul _
    refine integral_mono ?_ (Integrable.of_mem_Icc 0 1 (hLm h hh).aemeasurable
      (ae_of_all _ (hLb h))) hind
    refine Integrable.of_mem_Icc 0 1 hindm.aemeasurable (ae_of_all _ fun x => ?_)
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num)
    · exact (hind x).trans (hLb h x).2
  have h2 : 2 * RademacherComplexity D G m ≤ (2 / ρ) * RademacherComplexity D (Proj1 H) m := by
    have : (2 / ρ) = 2 * (1 / ρ) := by ring
    rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left hRG (by norm_num)
  simp only [hLf] at hrisk
  linarith
