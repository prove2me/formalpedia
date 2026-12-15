-- Prove2me | solution 1 for PairwiseRealize.sec_2_1_fractional_feasibility
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:22:29.598406+00:00
-- url     : https://prove2.me/submissions/7b176dbc-d62b-4f7d-8cf5-42333113e22b

import Mathlib
import Definitions.hex_16.hex_16.Def_PairwiseRealize_Model

open PairwiseRealize

lemma PR_Tmap_add (n : ℕ) (f g : Feat n → ℝ) : Tmap n (f + g) = Tmap n f + Tmap n g := by
  funext t
  rcases t with _ | i | p <;> simp [Tmap] <;> ring

lemma PR_Tmap_smul (n : ℕ) (c : ℝ) (f : Feat n → ℝ) : Tmap n (c • f) = c • Tmap n f := by
  funext t
  rcases t with _ | i | p <;> simp [Tmap] <;> ring

lemma PR_Tmap_zero (n : ℕ) : Tmap n (0 : Feat n → ℝ) = 0 := by
  funext t
  rcases t with _ | i | p <;> simp [Tmap]

lemma PR_Tmap_sum (n : ℕ) (U : Finset (Row n)) (p : Row n → ℝ) (f : Row n → Feat n → ℝ) :
    Tmap n (∑ x ∈ U, p x • f x) = ∑ x ∈ U, p x • Tmap n (f x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [PR_Tmap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PR_Tmap_add, PR_Tmap_smul, ih]

lemma PR_vvec_eq (n : ℕ) (x : Row n) : vvec n x = Tmap n (wvec n x) := by
  funext t
  rcases t with _ | i | p
  · simp [Tmap, vvec, wvec]
  · simp only [Tmap, vvec, wvec, sgn]; try ring
  · simp only [Tmap, vvec, wvec, sgn]; try ring

lemma PR_vR_eq (n : ℕ) (x : Row n) : vR n x = Tmap n (wR n x) := by
  funext t
  have h := congrFun (PR_vvec_eq n x) t
  unfold vR
  rw [h]
  rcases t with _ | i | p <;> simp [Tmap, wR]

lemma PR_Tmap_inj (n : ℕ) : Function.Injective (Tmap (R := ℝ) n) := by
  intro f g h
  have h0 : f Feat.total = g Feat.total := by
    have := congrFun h (Sum.inl ()); simpa [Tmap] using this
  have h1 : ∀ i, f (Feat.single i) = g (Feat.single i) := by
    intro i
    have := congrFun h (Sum.inr (Sum.inl i)); simp only [Tmap] at this; linarith
  funext t
  rcases t with u | i | p
  · cases u; exact h0
  · exact h1 i
  · have := congrFun h (Sum.inr (Sum.inr p)); simp only [Tmap] at this
    have a := h1 p.1.1; have b := h1 p.1.2
    linarith

lemma PR_centered_fun (n : ℕ) (U : Finset (Row n)) (b : Feat n → ℤ) (a : Row n → ℝ) :
    centered n U b = ∑ x ∈ U, a x • vE n x ↔
      (2 : ℝ) • Tmap n (fun g => (b g : ℝ)) = ∑ x ∈ U, (a x + 1) • vR n x := by
  unfold centered vE
  rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  constructor
  · intro h
    have h2 := congrArg WithLp.ofLp h
    funext t
    have h3 := congrFun h2 t
    simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h3
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [h3]
    apply Finset.sum_congr rfl; intros; ring
  · intro h
    apply (WithLp.ofLp_injective 2)
    funext t
    have h3 := congrFun h t
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h3
    simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [h3]
    apply Finset.sum_congr rfl; intros; ring

theorem solution (n : ℕ) :
    (∀ x : Row n, vvec n x = Tmap n (wvec n x)) ∧
    Function.Injective (Tmap (R := ℝ) n) ∧
    ∀ (U : Finset (Row n)) (b : Feat n → ℤ),
      centered n U b ∈ zonotope n U ↔
        ∃ p : Row n → ℝ, (∀ x ∈ U, p x ∈ Set.Icc (0 : ℝ) 1) ∧
          (fun f => (b f : ℝ)) = ∑ x ∈ U, p x • wR n x := by
  refine ⟨PR_vvec_eq n, PR_Tmap_inj n, ?_⟩
  intro U b
  constructor
  · rintro ⟨a, ha, hy⟩
    rw [PR_centered_fun] at hy
    refine ⟨fun x => (a x + 1) / 2, ?_, ?_⟩
    · intro x hx
      have := ha x hx
      simp only [Set.mem_Icc] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · apply PR_Tmap_inj n
      rw [PR_Tmap_sum]
      have : (2 : ℝ) • Tmap n (fun g => (b g : ℝ)) =
          (2 : ℝ) • ∑ x ∈ U, ((a x + 1) / 2) • Tmap n (wR n x) := by
        rw [hy, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [smul_smul, PR_vR_eq]; congr 1; ring
      exact smul_right_injective _ (two_ne_zero) this
  · rintro ⟨p, hp, hb⟩
    refine ⟨fun x => 2 * p x - 1, ?_, ?_⟩
    · intro x hx
      have := hp x hx
      simp only [Set.mem_Icc] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · rw [PR_centered_fun, hb, PR_Tmap_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [smul_smul, PR_vR_eq]; congr 1; ring
