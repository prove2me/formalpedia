-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.Supplement.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:55:36.025605+00:00
-- url     : https://prove2.me/submissions/ef64e313-9a56-40b5-8801-e9290f47b990

import Mathlib
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_87.hex_72.Thm_QuantumCycleColoring_FourColor_lemma_4_7

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor Matrix

namespace LB3

variable {d : Type} [Fintype d] [DecidableEq d]
set_option linter.unusedSectionVars false

abbrev Cfg (d : Type) := (d × d) × ((d × d) × ((d × d) × (d × d)))

/-- The 4-cycle state `Ψ(α₀,β₁) Ψ(α₁,β₂) Ψ(α₂,β₃) Ψ(α₃,β₀)`. -/
def Phi (Ψ : d × d → ℂ) (x : Cfg d) : ℂ :=
  Ψ (x.1.2, x.2.1.1) * Ψ (x.2.1.2, x.2.2.1.1) * Ψ (x.2.2.1.2, x.2.2.2.1) * Ψ (x.2.2.2.2, x.1.1)

noncomputable def ev (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ Q₃ : Matrix (d × d) (d × d) ℂ) : ℂ :=
  star (Phi Ψ) ⬝ᵥ ((Q₀ ⊗ₖ (Q₁ ⊗ₖ (Q₂ ⊗ₖ Q₃))) *ᵥ Phi Ψ)

lemma ev_sub0 (Ψ : d × d → ℂ) (Q Q' Q₁ Q₂ Q₃ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ (Q - Q') Q₁ Q₂ Q₃ = ev Ψ Q Q₁ Q₂ Q₃ - ev Ψ Q' Q₁ Q₂ Q₃ := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_sub1 (Ψ : d × d → ℂ) (Q₀ Q Q' Q₂ Q₃ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₀ (Q - Q') Q₂ Q₃ = ev Ψ Q₀ Q Q₂ Q₃ - ev Ψ Q₀ Q' Q₂ Q₃ := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_sub2 (Ψ : d × d → ℂ) (Q₀ Q₁ Q Q' Q₃ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₀ Q₁ (Q - Q') Q₃ = ev Ψ Q₀ Q₁ Q Q₃ - ev Ψ Q₀ Q₁ Q' Q₃ := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_sub3 (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ Q Q' : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₀ Q₁ Q₂ (Q - Q') = ev Ψ Q₀ Q₁ Q₂ Q - ev Ψ Q₀ Q₁ Q₂ Q' := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_nonneg (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ Q₃ : Matrix (d × d) (d × d) ℂ) (h₀ : Q₀.PosSemidef)
    (h₁ : Q₁.PosSemidef) (h₂ : Q₂.PosSemidef) (h₃ : Q₃.PosSemidef) : 0 ≤ (ev Ψ Q₀ Q₁ Q₂ Q₃).re :=
  (h₀.kronecker (h₁.kronecker (h₂.kronecker h₃))).re_dotProduct_nonneg (Phi Ψ)

def rotE : Cfg d ≃ Cfg d where
  toFun x := (x.2.1, (x.2.2.1, (x.2.2.2, x.1)))
  invFun x := (x.2.2.2, (x.1, (x.2.1, x.2.2.1)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma Phi_rot (Ψ : d × d → ℂ) (x : Cfg d) : Phi Ψ (rotE x) = Phi Ψ x := by
  simp only [Phi, rotE, Equiv.coe_fn_mk]; ring

lemma ev_rot (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ Q₃ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₁ Q₂ Q₃ Q₀ = ev Ψ Q₀ Q₁ Q₂ Q₃ := by
  unfold ev
  simp only [dotProduct, mulVec, Pi.star_apply]
  rw [← Equiv.sum_comp rotE]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp rotE, Phi_rot]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [Phi_rot]
  simp only [kroneckerMap_apply, rotE, Equiv.coe_fn_mk]
  ring

lemma mulVec_k111 (Q₀ : Matrix (d × d) (d × d) ℂ) (v : Cfg d → ℂ) (x : Cfg d) :
    ((Q₀ ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ
      (1 : Matrix (d × d) (d × d) ℂ)))) *ᵥ v) x = ∑ y₀, Q₀ x.1 y₀ * v (y₀, x.2) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x.2.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x.2.2.1]
    · rw [Finset.sum_eq_single x.2.2.2]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro c _
    simp [Ne.symm hb]
  · simp

lemma mulVec_kk11 (Q₀ Q₁ : Matrix (d × d) (d × d) ℂ) (v : Cfg d → ℂ) (x : Cfg d) :
    ((Q₀ ⊗ₖ (Q₁ ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (1 : Matrix (d × d) (d × d) ℂ)))) *ᵥ v) x =
      ∑ y₀, ∑ y₁, Q₀ x.1 y₀ * Q₁ x.2.1 y₁ * v (y₀, (y₁, x.2.2)) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₁ _
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x.2.2.1]
  · rw [Finset.sum_eq_single x.2.2.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro c _
    simp [Ne.symm hb]
  · simp

lemma mulVec_k1k1 (Q₀ Q₂ : Matrix (d × d) (d × d) ℂ) (v : Cfg d → ℂ) (x : Cfg d) :
    ((Q₀ ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (Q₂ ⊗ₖ (1 : Matrix (d × d) (d × d) ℂ)))) *ᵥ v) x =
      ∑ y₀, ∑ y₂, Q₀ x.1 y₀ * Q₂ x.2.2.1 y₂ * v (y₀, (x.2.1, (y₂, x.2.2.2))) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x.2.1]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y₂ _
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single x.2.2.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro c _
    simp [Ne.symm hb]
  · simp

def edgeE : Cfg d ≃ Cfg d where
  toFun x := ((x.1.2, x.2.1.1), ((x.2.1.2, x.2.2.1.1), ((x.2.2.1.2, x.2.2.2.1), (x.2.2.2.2, x.1.1))))
  invFun e := ((e.2.2.2.2, e.1.1), ((e.1.2, e.2.1.1), ((e.2.1.2, e.2.2.1.1), (e.2.2.1.2, e.2.2.2.1))))
  left_inv _ := rfl
  right_inv _ := rfl

lemma ev_one (Ψ : d × d → ℂ) :
    ev Ψ 1 1 1 1 = (∑ p, star (Ψ p) * Ψ p) ^ 4 := by
  have h1 : ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ
      ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (1 : Matrix (d × d) (d × d) ℂ)))) *ᵥ Phi Ψ = Phi Ψ := by
    funext x
    rw [mulVec_k111]
    simp [Matrix.one_apply]
  unfold ev
  rw [h1]
  simp only [dotProduct, Pi.star_apply]
  have h2 : ∀ x : Cfg d, star (Phi Ψ x) * Phi Ψ x =
      (fun e : Cfg d => star (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2.1 * Ψ e.2.2.2) *
        (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2.1 * Ψ e.2.2.2)) (edgeE x) := by
    intro x; rfl
  simp only [h2]
  rw [Equiv.sum_comp edgeE (fun e : Cfg d => star (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2.1 * Ψ e.2.2.2) *
    (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2.1 * Ψ e.2.2.2))]
  rw [show (∑ p, star (Ψ p) * Ψ p) ^ 4 = ∑ e₁, ∑ e₂, ∑ e₃, ∑ e₄,
      (star (Ψ e₁) * Ψ e₁) * ((star (Ψ e₂) * Ψ e₂) * ((star (Ψ e₃) * Ψ e₃) * (star (Ψ e₄) * Ψ e₄))) by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one, mul_assoc, mul_assoc,
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e₁ _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e₂ _
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e₃ _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e₁ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e₂ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e₃ _
  apply Finset.sum_congr rfl; intro e₄ _
  simp only [star_mul']
  ring

lemma rho_apply (Ψ : d × d → ℂ) (j j' : d) :
    ptraceA (ketBra Ψ) j j' = ∑ i, Ψ (i, j) * star (Ψ (i, j')) := by
  simp [ptraceA, ketBra, vecMulVec_apply]

lemma rhobar_apply (Ψ : d × d → ℂ) (i i' : d) :
    ptraceB (ketBra Ψ) i i' = ∑ j, Ψ (i, j) * star (Ψ (i', j)) := by
  simp [ptraceB, ketBra, vecMulVec_apply]

lemma inner_mass (Ψ : d × d → ℂ) (hΨ : ∑ p, star (Ψ p) * Ψ p = 1) (x₀ y₀ : d × d) :
    ∑ x' : (d × d) × ((d × d) × (d × d)), star (Phi Ψ (x₀, x')) * Phi Ψ (y₀, x') =
      (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (∑ j, Ψ (y₀.2, j) * star (Ψ (x₀.2, j))) := by
  have hΨ' : ∑ a, ∑ b, star (Ψ (a, b)) * Ψ (a, b) = 1 := by rw [← hΨ, Fintype.sum_prod_type]
  have e : ∑ x' : (d × d) × ((d × d) × (d × d)), star (Phi Ψ (x₀, x')) * Phi Ψ (y₀, x') =
      ∑ b₁, ∑ a₁, ∑ b₂, ∑ a₂, ∑ b₃, ∑ a₃, (Ψ (y₀.2, b₁) * star (Ψ (x₀.2, b₁))) *
        ((star (Ψ (a₁, b₂)) * Ψ (a₁, b₂)) * ((star (Ψ (a₂, b₃)) * Ψ (a₂, b₃)) *
          (Ψ (a₃, y₀.1) * star (Ψ (a₃, x₀.1))))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₁ _
    apply Finset.sum_congr rfl; intro a₁ _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₂ _
    apply Finset.sum_congr rfl; intro a₂ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₃ _
    apply Finset.sum_congr rfl; intro a₃ _
    simp only [Phi, star_mul']
    ring
  rw [e]
  have e2 : (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (∑ j, Ψ (y₀.2, j) * star (Ψ (x₀.2, j))) =
      (∑ b₁, Ψ (y₀.2, b₁) * star (Ψ (x₀.2, b₁))) *
        ((∑ a₁, ∑ b₂, star (Ψ (a₁, b₂)) * Ψ (a₁, b₂)) * ((∑ a₂, ∑ b₃, star (Ψ (a₂, b₃)) * Ψ (a₂, b₃)) *
          (∑ a₃, Ψ (a₃, y₀.1) * star (Ψ (a₃, x₀.1))))) := by
    rw [hΨ', one_mul, one_mul, mul_comm]
  rw [e2, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b₁ _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₂ _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₃ _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

lemma inner_energy (Ψ : d × d → ℂ) (hΨ : ∑ p, star (Ψ p) * Ψ p = 1) (x₀ x₁ y₀ y₁ : d × d) :
    ∑ x'' : (d × d) × (d × d), star (Phi Ψ (x₀, (x₁, x''))) * Phi Ψ (y₀, (y₁, x'')) =
      (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        (∑ j, Ψ (y₁.2, j) * star (Ψ (x₁.2, j))) := by
  have hΨ' : ∑ a, ∑ b, star (Ψ (a, b)) * Ψ (a, b) = 1 := by rw [← hΨ, Fintype.sum_prod_type]
  have e : ∑ x'' : (d × d) × (d × d), star (Phi Ψ (x₀, (x₁, x''))) * Phi Ψ (y₀, (y₁, x'')) =
      ∑ b₂, ∑ a₂, ∑ b₃, ∑ a₃, (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        ((Ψ (y₁.2, b₂) * star (Ψ (x₁.2, b₂))) * ((star (Ψ (a₂, b₃)) * Ψ (a₂, b₃)) *
          (Ψ (a₃, y₀.1) * star (Ψ (a₃, x₀.1))))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₂ _
    apply Finset.sum_congr rfl; intro a₂ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₃ _
    apply Finset.sum_congr rfl; intro a₃ _
    simp only [Phi, star_mul']
    ring
  rw [e]
  have e2 : (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        (∑ j, Ψ (y₁.2, j) * star (Ψ (x₁.2, j))) =
      (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        ((∑ b₂, Ψ (y₁.2, b₂) * star (Ψ (x₁.2, b₂))) * ((∑ a₂, ∑ b₃, star (Ψ (a₂, b₃)) * Ψ (a₂, b₃)) *
          (∑ a₃, Ψ (a₃, y₀.1) * star (Ψ (a₃, x₀.1))))) := by
    rw [hΨ', one_mul]; ring
  rw [e2, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₂ _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₂ _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₃ _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

lemma inner_far (Ψ : d × d → ℂ) (x₀ y₀ x₂ y₂ : d × d) :
    ∑ x₁ : d × d, ∑ x₃ : d × d, star (Phi Ψ (x₀, (x₁, (x₂, x₃)))) * Phi Ψ (y₀, (x₁, (y₂, x₃))) =
      ((∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (∑ j, Ψ (y₀.2, j) * star (Ψ (x₀.2, j)))) *
        ((∑ i, Ψ (i, y₂.1) * star (Ψ (i, x₂.1))) * (∑ j, Ψ (y₂.2, j) * star (Ψ (x₂.2, j)))) := by
  have e : ∑ x₁ : d × d, ∑ x₃ : d × d, star (Phi Ψ (x₀, (x₁, (x₂, x₃)))) * Phi Ψ (y₀, (x₁, (y₂, x₃))) =
      ∑ b₁, ∑ a₁, ∑ b₃, ∑ a₃, (Ψ (y₀.2, b₁) * star (Ψ (x₀.2, b₁))) *
        ((Ψ (a₁, y₂.1) * star (Ψ (a₁, x₂.1))) * ((Ψ (y₂.2, b₃) * star (Ψ (x₂.2, b₃))) *
          (Ψ (a₃, y₀.1) * star (Ψ (a₃, x₀.1))))) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₁ _
    apply Finset.sum_congr rfl; intro a₁ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₃ _
    apply Finset.sum_congr rfl; intro a₃ _
    simp only [Phi, star_mul']
    ring
  rw [e]
  have e2 : ((∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (∑ j, Ψ (y₀.2, j) * star (Ψ (x₀.2, j)))) *
        ((∑ i, Ψ (i, y₂.1) * star (Ψ (i, x₂.1))) * (∑ j, Ψ (y₂.2, j) * star (Ψ (x₂.2, j)))) =
      (∑ b₁, Ψ (y₀.2, b₁) * star (Ψ (x₀.2, b₁))) *
        ((∑ a₁, Ψ (a₁, y₂.1) * star (Ψ (a₁, x₂.1))) * ((∑ b₃, Ψ (y₂.2, b₃) * star (Ψ (x₂.2, b₃))) *
          (∑ a₃, Ψ (a₃, y₀.1) * star (Ψ (a₃, x₀.1))))) := by
    ring
  rw [e2, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b₁ _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₃ _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

lemma ev_mass (Ψ : d × d → ℂ) (hΨ : ∑ p, star (Ψ p) * Ψ p = 1) (P : Matrix (d × d) (d × d) ℂ) :
    ev Ψ P 1 1 1 = Matrix.trace (P * (ptraceA (ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) := by
  unfold ev
  simp only [dotProduct, Pi.star_apply, mulVec_k111]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, rho_apply, rhobar_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₀ _
  have : ∑ x' : (d × d) × ((d × d) × (d × d)), star (Phi Ψ (x₀, x')) *
      ∑ y₀, P (x₀, x').1 y₀ * Phi Ψ (y₀, (x₀, x').2) =
      ∑ y₀, P x₀ y₀ * ∑ x' : (d × d) × ((d × d) × (d × d)), star (Phi Ψ (x₀, x')) * Phi Ψ (y₀, x') := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₀ _
    apply Finset.sum_congr rfl; intro x' _
    ring
  rw [this]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [inner_mass Ψ hΨ]

lemma ev_energy (Ψ : d × d → ℂ) (hΨ : ∑ p, star (Ψ p) * Ψ p = 1) (P : Matrix (d × d) (d × d) ℂ) :
    ev Ψ P P 1 1 = Matrix.trace ((P ⊗ₖ P) * Matrix.reindex (regAssoc d) (regAssoc d)
      ((ptraceA (ketBra Ψ) ⊗ₖ ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) := by
  unfold ev
  simp only [dotProduct, Pi.star_apply, mulVec_kk11]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, rho_apply, rhobar_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₀ _
  conv_lhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₁ _
  have : ∑ x'' : (d × d) × (d × d), star (Phi Ψ (x₀, (x₁, x''))) *
      ∑ y₀, ∑ y₁, P (x₀, (x₁, x'')).1 y₀ * P (x₀, (x₁, x'')).2.1 y₁ * Phi Ψ (y₀, (y₁, (x₀, (x₁, x'')).2.2)) =
      ∑ y₀, ∑ y₁, P x₀ y₀ * P x₁ y₁ *
        ∑ x'' : (d × d) × (d × d), star (Phi Ψ (x₀, (x₁, x''))) * Phi Ψ (y₀, (y₁, x'')) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₀ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₁ _
    apply Finset.sum_congr rfl; intro x₂ _
    ring
  rw [this]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  apply Finset.sum_congr rfl; intro y₁ _
  rw [inner_energy Ψ hΨ]
  simp only [regAssoc, Equiv.coe_fn_symm_mk, ketBra, vecMulVec_apply, Pi.star_apply]

lemma ev_far (Ψ : d × d → ℂ) (P : Matrix (d × d) (d × d) ℂ) :
    ev Ψ P 1 P 1 = Matrix.trace (P * (ptraceA (ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) ^ 2 := by
  have hT : Matrix.trace (P * (ptraceA (ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) =
      ∑ x₀, ∑ y₀, P x₀ y₀ * (ptraceA (ketBra Ψ) y₀.1 x₀.1 * ptraceB (ketBra Ψ) y₀.2 x₀.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply]
  rw [hT, pow_two, Finset.sum_mul_sum]
  unfold ev
  simp only [dotProduct, Pi.star_apply, mulVec_k1k1]
  conv_lhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₀ _
  rw [Fintype.sum_prod_type]
  conv_lhs => enter [2, x₁]; rw [Fintype.sum_prod_type]
  conv_lhs => simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x₂, 2, x₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x₂]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x₂, 2, y₀, 2, x₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x₂, 2, y₀]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x₂ _
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro y₀ _
  apply Finset.sum_congr rfl; intro y₂ _
  have h1 : ∀ x₁ x₃ : d × d, star (Phi Ψ (x₀, (x₁, (x₂, x₃)))) *
      (P (x₀, (x₁, (x₂, x₃))).1 y₀ * P (x₀, (x₁, (x₂, x₃))).2.2.1 y₂ *
        Phi Ψ (y₀, ((x₀, (x₁, (x₂, x₃))).2.1, (y₂, (x₀, (x₁, (x₂, x₃))).2.2.2)))) =
      P x₀ y₀ * P x₂ y₂ * (star (Phi Ψ (x₀, (x₁, (x₂, x₃)))) * Phi Ψ (y₀, (x₁, (y₂, x₃)))) := by
    intro x₁ x₃; ring
  simp only [h1, ← Finset.mul_sum]
  rw [inner_far, rho_apply, rho_apply, rhobar_apply, rhobar_apply]
  ring

end LB3

open LB3

theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (hm₁ : 1 / 3 ≤ mass Λ P) (hm₂ : mass Λ P ≤ 1 / 2) :
    mass Λ P ^ 4 * (4 * mass Λ P - 1) ^ 2 / 4 ≤ energy Λ P := by
  have h47 := QuantumCycleColoring.FourColor.lemma_4_7 P hP hPI Λ hΛ hΛF
  simp only at h47
  obtain ⟨hM, hE⟩ := h47
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨdef
  have hΨ : ∑ p, star (Ψ p) * Ψ p = 1 := by
    have hF : ∑ i, ∑ j, ‖Λ i j‖ ^ 2 = 1 := by
      have := hΛF
      unfold frobNorm at this
      rw [Real.sqrt_eq_one] at this
      exact this
    rw [Fintype.sum_prod_type]
    have : ∀ i j, star (Ψ (i, j)) * Ψ (i, j) = ((‖Λ i j‖ ^ 2 : ℝ) : ℂ) := by
      intro i j
      simp only [hΨdef, vecM, conjM, Matrix.map_apply, star_star]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_one, ← hF]
    push_cast
    rfl
  set m := mass Λ P with hmdef
  set E := energy Λ P with hEdef
  have s0 : ev Ψ P 1 1 1 = (m : ℂ) := by rw [ev_mass Ψ hΨ, hM]
  have s1 : ev Ψ 1 P 1 1 = (m : ℂ) := by rw [← ev_rot Ψ 1 P 1 1, s0]
  have s2 : ev Ψ 1 1 P 1 = (m : ℂ) := by rw [← ev_rot Ψ 1 1 P 1, s1]
  have s3 : ev Ψ 1 1 1 P = (m : ℂ) := by rw [← ev_rot Ψ 1 1 1 P, s2]
  have p0 : ev Ψ P P 1 1 = (E : ℂ) := by rw [ev_energy Ψ hΨ, hE]
  have p1 : ev Ψ 1 P P 1 = (E : ℂ) := by rw [← ev_rot Ψ 1 P P 1, p0]
  have p2 : ev Ψ 1 1 P P = (E : ℂ) := by rw [← ev_rot Ψ 1 1 P P, p1]
  have p3 : ev Ψ P 1 1 P = (E : ℂ) := by rw [← ev_rot Ψ P 1 1 P, p2]
  have f0 : ev Ψ P 1 P 1 = ((m ^ 2 : ℝ) : ℂ) := by rw [ev_far, ← hM]; push_cast; ring
  have f1 : ev Ψ 1 P 1 P = ((m ^ 2 : ℝ) : ℂ) := by rw [← ev_rot Ψ 1 P 1 P, f0]
  have h1111 : ev Ψ 1 1 1 1 = 1 := by rw [ev_one, hΨ, one_pow]
  have hX := ev_nonneg Ψ (1 - P) (1 - P) (1 - P) (1 - P) hPI hPI hPI hPI
  have hA := ev_nonneg Ψ P P P (1 - P) hP hP hP hPI
  have h2 := ev_nonneg Ψ P P 1 P hP hP Matrix.PosSemidef.one hP
  have h3 := ev_nonneg Ψ P 1 P P hP Matrix.PosSemidef.one hP hP
  have h4 := ev_nonneg Ψ 1 P P P Matrix.PosSemidef.one hP hP hP
  simp only [ev_sub0, ev_sub1, ev_sub2, ev_sub3, h1111, s0, s1, s2, s3, p0, p1, p2, p3, f0, f1]
    at hX hA
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hX hA
  have hEb : m - 1 / 4 - m ^ 2 / 2 ≤ E := by nlinarith
  have hm4 : m ^ 4 ≤ 1 / 16 := by
    have : m ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ (by linarith) hm₂ 4
    norm_num at this ⊢; linarith
  have hq : (4 * m - 1) ^ 2 ≤ 1 := by nlinarith
  have hprod : m ^ 4 * (4 * m - 1) ^ 2 ≤ 1 / 16 := by
    have h0 : 0 ≤ m ^ 4 := by positivity
    have h0' : 0 ≤ (4 * m - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hlow : 1 / 36 ≤ m - 1 / 4 - m ^ 2 / 2 := by nlinarith
  linarith
