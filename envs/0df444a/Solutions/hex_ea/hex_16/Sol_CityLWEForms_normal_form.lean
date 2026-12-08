-- Prove2me | solution 1 for CityLWEForms.normal_form
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:26.223478+00:00
-- url     : https://prove2.me/submissions/2c342f5d-f372-421d-a5f2-d5a481459b2e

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

theorem prob_shear {Ω M Y R : Type} [Fintype Ω] [Fintype M] [Fintype Y] [Fintype R] [Nonempty R]
    (e : Ω ≃ M × (Y × R)) (F : Ω → Prop) (P : M → Prop) (E : Y → Prop)
    (h : ∀ ω, F ω ↔ P (e ω).1 ∧ E (e ω).2.1) : prob F = prob P * prob E := by
  have h1 := prob_congr_equiv e F (fun x : M × (Y × R) => P x.1 ∧ E x.2.1) h
  exact h1.trans ((prob_and_indep P (fun y : Y × R => E y.1)).trans (by rw [prob_fst]))

/-- Splitting `Fin (n + m)`-indexed tuples. -/
def splitVec (α : Type) (n m : ℕ) : (Fin (n + m) → α) ≃ (Fin n → α) × (Fin m → α) :=
  (Fin.appendEquiv n m).symm

/-- Splitting the rows of a matrix. -/
def splitMat (α : Type) (n m k : ℕ) :
    Matrix (Fin (n + m)) (Fin k) α ≃ Matrix (Fin n) (Fin k) α × Matrix (Fin m) (Fin k) α :=
  (Fin.appendEquiv (α := Fin k → α) n m).symm

theorem splitVec_fst {α : Type} {n m : ℕ} (f : Fin (n + m) → α) :
    (splitVec α n m f).1 = fun i => f (Fin.castAdd m i) := rfl

theorem splitVec_snd {α : Type} {n m : ℕ} (f : Fin (n + m) → α) :
    (splitVec α n m f).2 = fun i => f (Fin.natAdd n i) := rfl

theorem splitMat_fst {α : Type} {n m k : ℕ} (A : Matrix (Fin (n + m)) (Fin k) α) :
    (splitMat α n m k A).1 = A.submatrix (Fin.castAdd m) id := rfl

theorem splitMat_snd {α : Type} {n m k : ℕ} (A : Matrix (Fin (n + m)) (Fin k) α) :
    (splitMat α n m k A).2 = A.submatrix (Fin.natAdd n) id := rfl

/-- The change of variables `A₂ ↦ -A₂ A₁⁻¹` (identity when `A₁` is singular). -/
noncomputable def nfShear {q n m : ℕ} [NeZero q] (A₁ : Matrix (Fin n) (Fin n) (ZMod q)) :
    Matrix (Fin m) (Fin n) (ZMod q) ≃ Matrix (Fin m) (Fin n) (ZMod q) := by
  classical
  exact
    { toFun := fun A₂ => if IsUnit A₁.det then -(A₂ * A₁⁻¹) else A₂
      invFun := fun A' => if IsUnit A₁.det then -(A' * A₁) else A'
      left_inv := by
        intro A₂
        by_cases h : IsUnit A₁.det
        · simp [h, Matrix.nonsing_inv_mul_cancel_right _ _ h]
        · simp [h]
      right_inv := by
        intro A'
        by_cases h : IsUnit A₁.det
        · simp [h, Matrix.mul_nonsing_inv_cancel_right _ _ h]
        · simp [h] }

theorem nfShear_of_unit {q n m : ℕ} [NeZero q] (A₁ : Matrix (Fin n) (Fin n) (ZMod q))
    (h : IsUnit A₁.det) (A₂ : Matrix (Fin m) (Fin n) (ZMod q)) :
    nfShear A₁ A₂ = -(A₂ * A₁⁻¹) := by
  simp [nfShear, h]

theorem nfRed_eq_true_iff {q n m : ℕ} [NeZero q] {C : Type} (D : C → Inst q n m → Bool) (c : C)
    (x : Inst q n (n + m)) :
    nfRed D c x = true ↔ IsUnit (x.1.submatrix (Fin.castAdd m) id).det ∧
      D c (-(x.1.submatrix (Fin.natAdd n) id * (x.1.submatrix (Fin.castAdd m) id)⁻¹),
        (fun i => x.2 (Fin.natAdd n i)) +
          (-(x.1.submatrix (Fin.natAdd n) id * (x.1.submatrix (Fin.castAdd m) id)⁻¹)) *ᵥ
            (fun i => x.2 (Fin.castAdd m i))) = true := by
  unfold nfRed
  by_cases h : IsUnit (x.1.submatrix (Fin.castAdd m) id).det
  · simp [h]
  · simp [h]

theorem nf_cancel {q n m : ℕ} [NeZero q] (A₁ : Matrix (Fin n) (Fin n) (ZMod q))
    (A₂ : Matrix (Fin m) (Fin n) (ZMod q)) (h : IsUnit A₁.det) (s e₁ : Fin n → ZMod q)
    (e₂ : Fin m → ZMod q) :
    (A₂ *ᵥ s + e₂) + (-(A₂ * A₁⁻¹)) *ᵥ (A₁ *ᵥ s + e₁) = (-(A₂ * A₁⁻¹)) *ᵥ e₁ + e₂ := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.neg_mul,
    Matrix.nonsing_inv_mul_cancel_right _ _ h, Matrix.neg_mulVec]
  abel

theorem nf_real {q n m : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    prob (fun x : C × (Matrix (Fin (n + m)) (Fin n) (ZMod q) × σ.Ω × (Fin (n + m) → χ.Ω)) =>
        nfRed D x.1 (lweReal σ χ (n + m) x.2) = true) =
      pInv q n * prob (fun y : C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → χ.Ω) ×
        (Fin m → χ.Ω)) => D y.1 (lweReal (χ.pow n) χ m y.2) = true) := by
  classical
  let e : C × (Matrix (Fin (n + m)) (Fin n) (ZMod q) × σ.Ω × (Fin (n + m) → χ.Ω)) ≃
      Matrix (Fin n) (Fin n) (ZMod q) ×
        ((C × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → χ.Ω) × (Fin m → χ.Ω))) × σ.Ω) :=
    { toFun := fun x => ((splitMat _ n m n x.2.1).1,
        ((x.1, (nfShear (splitMat _ n m n x.2.1).1 (splitMat _ n m n x.2.1).2,
          (splitVec χ.Ω n m x.2.2.2).1, (splitVec χ.Ω n m x.2.2.2).2)), x.2.2.1))
      invFun := fun y => (y.2.1.1, ((splitMat _ n m n).symm (y.1, (nfShear y.1).symm y.2.1.2.1),
        y.2.2, (splitVec χ.Ω n m).symm (y.2.1.2.2.1, y.2.1.2.2.2)))
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  unfold pInv
  apply prob_shear e
  rintro ⟨c, A, ω, ε⟩
  rw [nfRed_eq_true_iff]
  apply and_congr_right
  intro h
  change IsUnit (A.submatrix (Fin.castAdd m) id).det at h
  have key := nf_cancel (A.submatrix (Fin.castAdd m) id) (A.submatrix (Fin.natAdd n) id) h
    (σ.draw ω) (fun i => χ.draw (ε (Fin.castAdd m i))) (fun i => χ.draw (ε (Fin.natAdd n i)))
  have hs := nfShear_of_unit _ h (A.submatrix (Fin.natAdd n) id)
  change D c (-(A.submatrix (Fin.natAdd n) id * (A.submatrix (Fin.castAdd m) id)⁻¹),
      (A.submatrix (Fin.natAdd n) id *ᵥ σ.draw ω + fun i => χ.draw (ε (Fin.natAdd n i))) +
        (-(A.submatrix (Fin.natAdd n) id * (A.submatrix (Fin.castAdd m) id)⁻¹)) *ᵥ
          (A.submatrix (Fin.castAdd m) id *ᵥ σ.draw ω +
            fun i => χ.draw (ε (Fin.castAdd m i)))) = true ↔
    D c (nfShear (A.submatrix (Fin.castAdd m) id) (A.submatrix (Fin.natAdd n) id),
      nfShear (A.submatrix (Fin.castAdd m) id) (A.submatrix (Fin.natAdd n) id) *ᵥ
        (fun i => χ.draw (ε (Fin.castAdd m i))) + fun i => χ.draw (ε (Fin.natAdd n i))) = true
  rw [key, hs]

theorem nf_ideal {q n m : ℕ} [NeZero q] {C : Type} [Fintype C] (D : C → Inst q n m → Bool) :
    prob (fun x : C × Inst q n (n + m) => nfRed D x.1 (id x.2) = true) =
      pInv q n * prob (fun y : C × Inst q n m => D y.1 (id y.2) = true) := by
  classical
  let e : C × Inst q n (n + m) ≃
      Matrix (Fin n) (Fin n) (ZMod q) × ((C × Inst q n m) × (Fin n → ZMod q)) :=
    { toFun := fun x => ((splitMat _ n m n x.2.1).1,
        ((x.1, (nfShear (splitMat _ n m n x.2.1).1 (splitMat _ n m n x.2.1).2,
          (splitVec _ n m x.2.2).2 +
            (-((splitMat _ n m n x.2.1).2 * (splitMat _ n m n x.2.1).1⁻¹)) *ᵥ
              (splitVec _ n m x.2.2).1)), (splitVec _ n m x.2.2).1))
      invFun := fun y => (y.2.1.1, ((splitMat _ n m n).symm (y.1, (nfShear y.1).symm y.2.1.2.1),
        (splitVec _ n m).symm (y.2.2, y.2.1.2.2 -
          (-((nfShear y.1).symm y.2.1.2.1 * y.1⁻¹)) *ᵥ y.2.2)))
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  unfold pInv
  apply prob_shear e
  rintro ⟨c, A, b⟩
  rw [nfRed_eq_true_iff]
  apply and_congr_right
  intro h
  change IsUnit (A.submatrix (Fin.castAdd m) id).det at h
  have hs := nfShear_of_unit _ h (A.submatrix (Fin.natAdd n) id)
  change D c (-(A.submatrix (Fin.natAdd n) id * (A.submatrix (Fin.castAdd m) id)⁻¹),
      (fun i => b (Fin.natAdd n i)) +
        (-(A.submatrix (Fin.natAdd n) id * (A.submatrix (Fin.castAdd m) id)⁻¹)) *ᵥ
          (fun i => b (Fin.castAdd m i))) = true ↔
    D c (nfShear (A.submatrix (Fin.castAdd m) id) (A.submatrix (Fin.natAdd n) id),
      (fun i => b (Fin.natAdd n i)) +
        (-(A.submatrix (Fin.natAdd n) id * (A.submatrix (Fin.castAdd m) id)⁻¹)) *ᵥ
          (fun i => b (Fin.castAdd m i))) = true
  rw [hs]

theorem normal_form_aux {q n m : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (nfRed D) = pInv q n * advLWE (χ.pow n) χ D := by
  have hp : 0 ≤ pInv q n := prob_nonneg' _
  unfold advLWE adv
  rw [nf_real, nf_ideal, ← mul_sub, abs_mul, abs_of_nonneg hp]
  rfl

end CityLWEForms

open CityLWEForms Matrix in
theorem solution {q n m : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : CityLWEForms.Dist (Fin n → ZMod q)) (χ : CityLWEForms.Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (nfRed D) = pInv q n * advLWE (χ.pow n) χ D :=
  CityLWEForms.normal_form_aux σ χ D
