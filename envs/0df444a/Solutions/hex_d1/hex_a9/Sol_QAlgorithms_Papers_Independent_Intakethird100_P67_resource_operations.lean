-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.resource_operations
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:50:42.355836+00:00
-- url     : https://prove2.me/submissions/ef77bbc5-e068-4453-8c7a-2ab03f0ede5d

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67

lemma p67ro_registerSwap_comm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix (I × I) (I × I) ℂ)
    (hA : ∀ a b c d, A (b, a) (d, c) = A (a, b) (c, d)) :
    registerSwap * A = A * registerSwap := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  have h1 : ((registerSwap : Matrix (I × I) (I × I) ℂ) * A) (x1, x2) (y1, y2) = A (x2, x1) (y1, y2) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x2, x1)]
    · simp [registerSwap]
    · rintro ⟨z1, z2⟩ _ hz
      have : ¬ (x1 = z2 ∧ x2 = z1) := by
        rintro ⟨rfl, rfl⟩; exact hz rfl
      simp [registerSwap, this]
    · simp
  have h2 : (A * (registerSwap : Matrix (I × I) (I × I) ℂ)) (x1, x2) (y1, y2) = A (x1, x2) (y2, y1) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (y2, y1)]
    · simp [registerSwap]
    · rintro ⟨z1, z2⟩ _ hz
      have : ¬ (z1 = y2 ∧ z2 = y1) := by
        rintro ⟨rfl, rfl⟩; exact hz rfl
      simp [registerSwap, this]
    · simp
  rw [h1, h2, ← hA x2 x1 y1 y2]

lemma p67ro_dcs_comm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix (I × I) (I × I) ℂ) (hA : registerSwap * A = A * registerSwap) :
    doubleControlledSwap * Matrix.kronecker A (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      Matrix.kronecker A (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) * doubleControlledSwap := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  set B : Matrix (I × I) (I × I) ℂ := if x2.1 && x2.2 then registerSwap else 1 with hB
  have hBA : B * A = A * B := by
    rw [hB]; split_ifs
    · exact hA
    · simp
  have lhs : ((doubleControlledSwap : Matrix ((I × I) × (Bool × Bool)) ((I × I) × (Bool × Bool)) ℂ) * Matrix.kronecker A (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ))
      (x1, x2) (y1, y2) = if x2 = y2 then (B * A) x1 y1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single y2]
    · split_ifs with h
      · subst h
        simp [doubleControlledSwap, Matrix.kronecker, Matrix.kroneckerMap_apply,
          Matrix.mul_apply, hB]
      · simp [doubleControlledSwap, Matrix.kronecker, Matrix.kroneckerMap_apply, h]
    · intro b _ hb
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, hb]
    · simp
  have rhs : (Matrix.kronecker A (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) * (doubleControlledSwap : Matrix ((I × I) × (Bool × Bool)) ((I × I) × (Bool × Bool)) ℂ))
      (x1, x2) (y1, y2) = if x2 = y2 then (A * B) x1 y1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single x2]
    · split_ifs with h
      · subst h
        simp [doubleControlledSwap, Matrix.kronecker, Matrix.kroneckerMap_apply,
          Matrix.mul_apply, hB]
      · simp [doubleControlledSwap, Matrix.kronecker, Matrix.kroneckerMap_apply, h]
    · intro b _ hb
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Ne.symm hb]
    · simp
  rw [lhs, rhs, hBA]

theorem solution.{u_1, u_6} {I : Type u_1} [Fintype I] [DecidableEq I]
    {G : Type u_6} [Group G] (R : G →* Matrix.unitaryGroup I ℂ)
    (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    (∀ g : G, doubleControlledSwap * Matrix.kronecker
      (Matrix.kronecker (R g : Matrix I I ℂ) (R g : Matrix I I ℂ)) (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      Matrix.kronecker (Matrix.kronecker (R g : Matrix I I ℂ) (R g : Matrix I I ℂ))
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) * doubleControlledSwap) ∧
    (doubleControlledSwap * Matrix.kronecker
      (Matrix.kronecker H (1 : Matrix I I ℂ) + Matrix.kronecker (1 : Matrix I I ℂ) H) (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      Matrix.kronecker (Matrix.kronecker H (1 : Matrix I I ℂ) + Matrix.kronecker (1 : Matrix I I ℂ) H)
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) * doubleControlledSwap) ∧
    (∀ (V : Matrix.unitaryGroup (Bool × Bool) ℂ) (g : G),
      Matrix.kronecker (1 : Matrix (I × I) (I × I) ℂ) (V : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        Matrix.kronecker (Matrix.kronecker (R g : Matrix I I ℂ) (R g : Matrix I I ℂ)) (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      Matrix.kronecker (Matrix.kronecker (R g : Matrix I I ℂ) (R g : Matrix I I ℂ)) (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        Matrix.kronecker (1 : Matrix (I × I) (I × I) ℂ) (V : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ∧
    (∀ V : Matrix.unitaryGroup (Bool × Bool) ℂ,
      Matrix.kronecker (1 : Matrix (I × I) (I × I) ℂ) (V : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        Matrix.kronecker (Matrix.kronecker H (1 : Matrix I I ℂ) + Matrix.kronecker (1 : Matrix I I ℂ) H)
          (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      Matrix.kronecker (Matrix.kronecker H (1 : Matrix I I ℂ) + Matrix.kronecker (1 : Matrix I I ℂ) H)
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) * Matrix.kronecker (1 : Matrix (I × I) (I × I) ℂ) (V : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ∧
    (∀ sigma : Matrix (Bool × Bool) (Bool × Bool) ℂ, IsDensityMatrix sigma → densityConjugation 1 sigma = sigma) := by
  refine ⟨fun g => ?_, ?_, fun V g => ?_, fun V => ?_, fun sigma _ => ?_⟩
  · apply p67ro_dcs_comm
    apply p67ro_registerSwap_comm
    intro a b c d
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_comm]
  · apply p67ro_dcs_comm
    apply p67ro_registerSwap_comm
    intro a b c d
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, add_comm]
  · simp only [Matrix.kronecker]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  · simp only [Matrix.kronecker]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  · simp [densityConjugation]
