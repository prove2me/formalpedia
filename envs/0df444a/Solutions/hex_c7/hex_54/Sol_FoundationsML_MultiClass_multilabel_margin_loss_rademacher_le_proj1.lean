-- Prove2me | solution 1 for FoundationsML.MultiClass.multilabel_margin_loss_rademacher_le_proj1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:35:53.456051+00:00
-- url     : https://prove2.me/submissions/bf0f4896-445d-4af7-b18e-5857da02df9d

import Theorems.hex_4d.hex_30.Thm_FoundationsML_SVM_talagrands_lemma_v2
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

open FoundationsML.MultiClass

namespace ML1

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


lemma avg_bdd {Z : Type*} {m : ℕ} (F : Set (Z → ℝ)) (S : Fin m → Z) (M : ℝ)
    (hFb : ∀ f ∈ F, ∀ i, |f (S i)| ≤ M) (σ : Fin m → Bool) :
    BddAbove ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' F) := by
  refine ⟨|M|, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · refine le_trans (le_abs_self _) (avg_abs_le hm _ |M| fun i => ?_)
    rw [abs_mul]
    have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact (hFb g hg i).trans (le_abs_self M)

lemma erc_mono {Z : Type*} {m : ℕ} (F G : Set (Z → ℝ)) (hFG : F ⊆ G) (hF : F.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hGb : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity F S ≤ EmpiricalRademacherComplexity G S := by
  unfold EmpiricalRademacherComplexity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  exact csSup_le_csSup (avg_bdd G S M hGb σ) (hF.image _) (Set.image_mono hFG)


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


lemma avg_le_one {m : ℕ} (c : Fin m → ℝ) (h : ∀ i, c i ≤ 1) : (1 / (m : ℝ)) * ∑ i, c i ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    calc (1 / (m : ℝ)) * ∑ i, c i ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
      _ = 1 := by simp; field_simp

lemma sgn_abs (b : Bool) : |(if b then (1 : ℝ) else -1)| = 1 := by cases b <;> simp

end ML1

open ML1 in
theorem solution {X : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k → Bool) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ h ∈ H, g = fun x => (1 / (k : ℝ)) *
          ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l))} S ≤
      (1 / ρ) * EmpiricalRademacherComplexity (Proj1 H) S := by
  classical
  obtain ⟨M, hM⟩ := hHb
  rcases H.eq_empty_or_nonempty with hHe | ⟨h0, hh0⟩
  · subst hHe
    have e1 : {g : X → ℝ | ∃ h ∈ (∅ : Set (X × Fin k → ℝ)), g = fun x => (1 / (k : ℝ)) *
          ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l))} = ∅ := by
      ext g; simp
    have e2 : Proj1 (∅ : Set (X × Fin k → ℝ)) = ∅ := by ext g; simp [Proj1]
    rw [e1, e2]; simp [EmpiricalRademacherComplexity]
  set sg : Fin m → Bool → ℝ := fun _ b => if b then (1 : ℝ) else -1 with hsg
  set Φl : Fin k → (X × Fin k → ℝ) → Fin m → ℝ := fun l h i =>
    MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l)) with hΦl
  have hΦmem : ∀ l h i, Φl l h i ∈ Set.Icc (0 : ℝ) 1 := fun l h i => mlf_mem ρ hρ _
  set G : Set (X → ℝ) := {g : X → ℝ | ∃ h ∈ H, g = fun x => (1 / (k : ℝ)) *
          ∑ l, MarginLossFunction ρ ((if f x l then (1 : ℝ) else -1) * h (x, l))} with hGdef
  have hbddl : ∀ (l : Fin k) (σ : Fin m → Bool), BddAbove ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * Φl l h i) '' H) := by
    intro l σ
    refine ⟨1, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    refine avg_le_one _ fun i => ?_
    have := hΦmem l h i
    split_ifs
    · linarith [this.2]
    · linarith [this.1]
  have hper : ∀ σ : Fin m → Bool, sSup ((fun g : X → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) ≤
      (1 / (k : ℝ)) * ∑ l, sSup ((fun h : X × Fin k → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * Φl l h i) '' H) := by
    intro σ
    refine csSup_le ⟨_, _, ⟨h0, hh0, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    have e : (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        ((1 / (k : ℝ)) * ∑ l, MarginLossFunction ρ
          ((if f (S i) l then (1 : ℝ) else -1) * h (S i, l))) =
        (1 / (k : ℝ)) * ∑ l, ((1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * Φl l h i) := by
      simp only [hΦl, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun l _ => le_csSup (hbddl l σ) ⟨h, hh, rfl⟩
  -- Talagrand per label
  have htal : ∀ l : Fin k, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((fun h : X × Fin k → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * Φl l h i) '' H) ≤
      (1 / ρ) * EmpiricalRademacherComplexity (Proj1 H) S := by
    intro l
    set Hl : Set (X → ℝ) := (fun h : X × Fin k → ℝ => fun x => h (x, l)) '' H with hHl
    have hT := FoundationsML.SVM.talagrands_lemma_v2 Hl
      ⟨-M, M, by rintro _ ⟨h, hh, rfl⟩ x; exact abs_le.1 (hM h hh _)⟩ S
      (fun i t => MarginLossFunction ρ ((if f (S i) l then (1 : ℝ) else -1) * t)) (1 / ρ)
      (by positivity) (fun i x y => by
        refine (mlf_lip ρ hρ _ _).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul, sgn_abs, one_mul])
    rw [hHl] at hT
    simp only [Set.image_image] at hT
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine erc_mono ((fun h : X × Fin k → ℝ => fun x => h (x, l)) '' H) (Proj1 H) ?_
      ⟨_, h0, hh0, rfl⟩ S M ?_
    · rintro _ ⟨h, hh, rfl⟩; exact ⟨h, hh, l, rfl⟩
    · rintro _ ⟨h, hh, y, rfl⟩ i; exact hM h hh _
  unfold EmpiricalRademacherComplexity
  calc (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((fun g : X → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)
      ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, (1 / (k : ℝ)) * ∑ l, sSup ((fun h : X × Fin k → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * Φl l h i) '' H) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hper σ) (by positivity)
    _ = (1 / (k : ℝ)) * ∑ l, ((1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun h : X × Fin k → ℝ =>
          (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * Φl l h i) '' H)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => ?_
        ring
    _ ≤ (1 / (k : ℝ)) * ∑ _l : Fin k, (1 / ρ) * EmpiricalRademacherComplexity (Proj1 H) S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => htal l) (by positivity)
    _ = (1 / ρ) * EmpiricalRademacherComplexity (Proj1 H) S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        field_simp
    _ = _ := by unfold EmpiricalRademacherComplexity; rfl
