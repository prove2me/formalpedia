-- Prove2me | solution 1 for KeylQIT.Covariant.theorem_3_2_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:01:17.294977+00:00
-- url     : https://prove2.me/submissions/10e8fd31-8516-421c-959e-296c81d5c674

import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
import Definitions.hex_88.hex_f4.Def_KeylQIT_Channels_IsStinespringDilation
import Definitions.hex_20.hex_3b.Def_KeylQIT_Covariant_IsCovariant

open scoped Matrix Kronecker ComplexOrder

namespace KeylQIT.Covariant
open KeylQIT.Channels

def choiM {n1 n2 : Type} [DecidableEq n1] (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) :
    Matrix (n1 × n2) (n1 × n2) ℂ := fun p q => T (Matrix.single p.1 q.1 (1:ℂ)) p.2 q.2

lemma choi_psd {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (h : IsCompletelyPositive T) :
    (choiM T).PosSemidef := by
  classical
  let r := Fintype.card n1
  let e : n1 ≃ Fin r := Fintype.equivFin n1
  let v : n1 × Fin r → ℂ := fun p => if p.2 = e p.1 then 1 else 0
  have hA : (Matrix.vecMulVec v (star v)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have := (h r _ hA).submatrix (fun p : n1 × n2 => (p.2, e p.1))
  convert this using 1
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiM, Matrix.submatrix_apply, tensorId]
  have hh : (fun i_1 j_1 => Matrix.vecMulVec v (star v) (i_1, e i) (j_1, e j)) = Matrix.single i j (1:ℂ) := by
    ext x y
    simp [Matrix.vecMulVec_apply, v, Matrix.single_apply, e.apply_eq_iff_eq]
    by_cases h1 : i = x <;> by_cases h2 : j = y <;> simp [h1, h2]
  rw [hh]

lemma T_eq_sum {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (A : Matrix n1 n1 ℂ) (a b : n2) :
    T A a b = ∑ i, ∑ j, A i j * choiM T (i, a) (j, b) := by
  have h1 : ∀ i j, Matrix.single i j (A i j) = A i j • Matrix.single i j (1:ℂ) := by
    intro i j; ext x y; simp [Matrix.single_apply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [h1, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, choiM, smul_eq_mul]


def Vof {n1 n2 k : Type} (S : Matrix k (n1 × n2) ℂ) : Matrix (n1 × k) n2 ℂ :=
  fun p b => S p.2 (p.1, b)

lemma stine_of_factor {n1 n2 k : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [Fintype k]
    [DecidableEq k]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (S : Matrix k (n1 × n2) ℂ)
    (hS : Sᴴ * S = choiM T) : IsStinespringDilation T (Vof S) := by
  intro A
  ext a b
  rw [T_eq_sum, ← hS]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vof, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [mul_ite, ite_mul, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Finset.sum_comm]

lemma Vof_mul {n1 n2 k : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    [Fintype k] (S : Matrix k (n1 × n2) ℂ) (N : Matrix n2 n2 ℂ) :
    Vof S * N = Vof (S * (1 : Matrix n1 n1 ℂ) ⊗ₖ N) := by
  ext ⟨j, c⟩ b
  simp [Vof, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, Finset.sum_ite_eq]

lemma kron_Vof {n1 n2 k : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    [Fintype k] (S : Matrix k (n1 × n2) ℂ) (N1 : Matrix n1 n1 ℂ) (Nk : Matrix k k ℂ) :
    (N1 ⊗ₖ Nk) * Vof S = Vof (Nk * S * (N1ᵀ ⊗ₖ (1 : Matrix n2 n2 ℂ))) := by
  ext ⟨j, c⟩ b
  simp [Vof, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring


lemma sum4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ b, ∑ c, ∑ a, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, F a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, F a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

lemma choi_cov {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hcov : IsCovariant π1 π2 T) (g : G) :
    ((π1 g : Matrix n1 n1 ℂ).map (starRingEnd ℂ) ⊗ₖ (π2 g : Matrix n2 n2 ℂ))ᴴ * choiM T *
      ((π1 g : Matrix n1 n1 ℂ).map (starRingEnd ℂ) ⊗ₖ (π2 g : Matrix n2 n2 ℂ)) = choiM T := by
  set P1 : Matrix n1 n1 ℂ := (π1 g : Matrix n1 n1 ℂ) with hP1
  set P2 : Matrix n2 n2 ℂ := (π2 g : Matrix n2 n2 ℂ) with hP2
  have h2 : P2ᴴ * P2 = 1 := Matrix.mem_unitaryGroup_iff'.mp (π2 g).2
  have key : ∀ (i j : n1) (c d : n2),
      ∑ k, ∑ l, P1 k i * (starRingEnd ℂ) (P1 l j) * choiM T (k, c) (l, d) =
        (P2 * T (Matrix.single i j (1:ℂ)) * P2ᴴ) c d := by
    intro i j c d
    have hc := hcov g (Matrix.single i j (1:ℂ))
    have := T_eq_sum T (P1 * Matrix.single i j (1:ℂ) * P1ᴴ) c d
    rw [hc] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have : (P1 * Matrix.single i j (1:ℂ) * P1ᴴ) k l = P1 k i * (starRingEnd ℂ) (P1 l j) := by
      simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [this]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Fintype.sum_prod_type]
  have step : ∀ x x1 : _, (∑ x_2, ∑ x_3, star ((starRingEnd ℂ) (P1 x_2 i) * P2 x_3 a) * choiM T (x_2, x_3) (x, x1)) *
          ((starRingEnd ℂ) (P1 x j) * P2 x1 b) = ∑ x_2, ∑ x_3, (star (P2 x_3 a) * P1 x_2 i * (starRingEnd ℂ) (P1 x j) * choiM T (x_2, x_3) (x, x1) * P2 x1 b) := by
    intro x x1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    simp only [star_mul', Complex.star_def, map_mul, Complex.conj_conj]
    ring
  simp only [step]
  have e1 : ∑ x, ∑ x1, ∑ x_2, ∑ x_3, (star (P2 x_3 a) * P1 x_2 i * (starRingEnd ℂ) (P1 x j) * choiM T (x_2, x_3) (x, x1) * P2 x1 b) = ∑ c, ∑ d, star (P2 c a) * (∑ k, ∑ l, P1 k i * (starRingEnd ℂ) (P1 l j) * choiM T (k, c) (l, d)) * P2 d b := by
    rw [sum4]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1]
  simp only [key]
  have hm : ∀ X : Matrix n2 n2 ℂ, P2ᴴ * (P2 * X * P2ᴴ) * P2 = X := by
    intro X
    calc P2ᴴ * (P2 * X * P2ᴴ) * P2 = (P2ᴴ * P2) * X * (P2ᴴ * P2) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [h2]; simp
  have := congrFun (congrFun (hm (T (Matrix.single i j (1:ℂ)))) a) b
  rw [show choiM T (i, a) (j, b) = T (Matrix.single i j (1:ℂ)) a b from rfl, ← this]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]


section sq
open scoped MatrixOrder

lemma sqrt_exists {m : Type} [Fintype m] [DecidableEq m] (C : Matrix m m ℂ) (hC : C.PosSemidef) :
    ∃ S : Matrix m m ℂ, S.PosSemidef ∧ S * S = C ∧ ∀ W : Matrix m m ℂ, Wᴴ * W = 1 → W * Wᴴ = 1 → Wᴴ * C * W = C → Wᴴ * S * W = S := by
  have h0 : 0 ≤ C := hC.nonneg
  have hS : (CFC.sqrt C).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  refine ⟨CFC.sqrt C, hS, CFC.sqrt_mul_sqrt_self C h0, ?_⟩
  intro W h1 h2 h3
  have hS' : (Wᴴ * CFC.sqrt C * W).PosSemidef := hS.conjTranspose_mul_mul_same W
  have hsq : (Wᴴ * CFC.sqrt C * W) * (Wᴴ * CFC.sqrt C * W) = C := by
    calc (Wᴴ * CFC.sqrt C * W) * (Wᴴ * CFC.sqrt C * W)
        = Wᴴ * (CFC.sqrt C * (W * Wᴴ) * CFC.sqrt C) * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * (CFC.sqrt C * CFC.sqrt C) * W := by rw [h2]; simp
      _ = C := by rw [CFC.sqrt_mul_sqrt_self C h0]; exact h3
  have := CFC.sqrt_unique (a := C) (b := Wᴴ * CFC.sqrt C * W) hsq (Matrix.nonneg_iff_posSemidef.mpr hS')
  exact this.symm

end sq

def Wrep {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (P1 : Matrix n1 n1 ℂ) (P2 : Matrix n2 n2 ℂ) : Matrix (n1 × n2) (n1 × n2) ℂ :=
  P1.map (starRingEnd ℂ) ⊗ₖ P2

lemma conj_unit {n1 : Type} [Fintype n1] [DecidableEq n1] (P1 : Matrix n1 n1 ℂ)
    (h1 : P1ᴴ * P1 = 1) : (P1.map (starRingEnd ℂ))ᴴ * P1.map (starRingEnd ℂ) = 1 := by
  ext a b
  have := congrArg (fun M : Matrix n1 n1 ℂ => (starRingEnd ℂ) (M a b)) h1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum, map_mul,
    Matrix.one_apply] at this ⊢
  simp only [Complex.star_def, Complex.conj_conj] at this ⊢
  rw [this]; split_ifs <;> simp

lemma Wrep_unit {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (P1 : Matrix n1 n1 ℂ) (P2 : Matrix n2 n2 ℂ) (h1 : P1ᴴ * P1 = 1)
    (h2 : P2ᴴ * P2 = 1) : (Wrep P1 P2)ᴴ * Wrep P1 P2 = 1 := by
  unfold Wrep
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conj_unit P1 h1, h2,
    Matrix.one_kronecker_one]


lemma conj_unit' {n1 : Type} [Fintype n1] [DecidableEq n1] (P1 : Matrix n1 n1 ℂ)
    (h1 : P1 * P1ᴴ = 1) : P1.map (starRingEnd ℂ) * P1ᵀ = 1 := by
  ext a b
  have := congrArg (fun M : Matrix n1 n1 ℂ => (starRingEnd ℂ) (M a b)) h1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum, map_mul,
    Matrix.one_apply, Matrix.transpose_apply] at this ⊢
  simp only [Complex.star_def, Complex.conj_conj] at this ⊢
  rw [this]; split_ifs <;> simp

lemma Wrep_mul {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (P Q : Matrix n1 n1 ℂ) (P' Q' : Matrix n2 n2 ℂ) :
    Wrep (P * Q) (P' * Q') = Wrep P P' * Wrep Q Q' := by
  unfold Wrep
  rw [Matrix.map_mul (f := starRingEnd ℂ), Matrix.mul_kronecker_mul]

lemma Wrep_one {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2] :
    Wrep (1 : Matrix n1 n1 ℂ) (1 : Matrix n2 n2 ℂ) = 1 := by
  unfold Wrep
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_kronecker_one]

theorem thm_main {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsChannel T) (hcov : IsCovariant π1 π2 T) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (πt : G →* Matrix.unitaryGroup k ℂ)
      (V : Matrix (n1 × k) n2 ℂ),
      (∀ U : G, V * (π2 U : Matrix n2 n2 ℂ) =
        ((π1 U : Matrix n1 n1 ℂ) ⊗ₖ (πt U : Matrix k k ℂ)) * V) ∧
      KeylQIT.Channels.IsStinespringDilation T V := by
  have hunit : ∀ g : G, Wrep (π1 g : Matrix n1 n1 ℂ) (π2 g : Matrix n2 n2 ℂ) ∈
      Matrix.unitaryGroup (n1 × n2) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff']
    exact Wrep_unit _ _ (Matrix.mem_unitaryGroup_iff'.mp (π1 g).2) (Matrix.mem_unitaryGroup_iff'.mp (π2 g).2)
  let πt : G →* Matrix.unitaryGroup (n1 × n2) ℂ :=
    { toFun := fun g => ⟨Wrep (π1 g : Matrix n1 n1 ℂ) (π2 g : Matrix n2 n2 ℂ), hunit g⟩
      map_one' := by
        apply Subtype.ext
        simp [Wrep_one]
      map_mul' := by
        intro x y
        apply Subtype.ext
        simp [Wrep_mul] }
  obtain ⟨S, hSpsd, hSS, hcomm⟩ := sqrt_exists (choiM T) (choi_psd T hT.1)
  have hSh : Sᴴ = S := hSpsd.1
  have hfac : Sᴴ * S = choiM T := by rw [hSh]; exact hSS
  refine ⟨n1 × n2, inferInstance, inferInstance, πt, Vof S, ?_, stine_of_factor T S hfac⟩
  intro g
  have e1 : (π1 g : Matrix n1 n1 ℂ)ᴴ * (π1 g : Matrix n1 n1 ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (π1 g).2
  have e1' : (π1 g : Matrix n1 n1 ℂ) * (π1 g : Matrix n1 n1 ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (π1 g).2
  have e2 : (π2 g : Matrix n2 n2 ℂ)ᴴ * (π2 g : Matrix n2 n2 ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (π2 g).2
  set W := Wrep (π1 g : Matrix n1 n1 ℂ) (π2 g : Matrix n2 n2 ℂ) with hW
  have hW1 : Wᴴ * W = 1 := Wrep_unit _ _ e1 e2
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.mp hW1
  have hCW : Wᴴ * choiM T * W = choiM T := choi_cov π1 π2 T hcov g
  have hSW : Wᴴ * S * W = S := hcomm W hW1 hW2 hCW
  have hSW' : S * W = W * S := by
    calc S * W = (W * Wᴴ) * S * W := by rw [hW2, Matrix.one_mul]
      _ = W * (Wᴴ * S * W) := by simp only [Matrix.mul_assoc]
      _ = W * S := by rw [hSW]
  show Vof S * (π2 g : Matrix n2 n2 ℂ) = _ * Vof S
  change _ = ((π1 g : Matrix n1 n1 ℂ) ⊗ₖ W) * Vof S
  rw [Vof_mul, kron_Vof]
  congr 1
  have hk : W * ((π1 g : Matrix n1 n1 ℂ)ᵀ ⊗ₖ (1 : Matrix n2 n2 ℂ)) = (1 : Matrix n1 n1 ℂ) ⊗ₖ (π2 g : Matrix n2 n2 ℂ) := by
    rw [hW]; unfold Wrep
    rw [← Matrix.mul_kronecker_mul, conj_unit' _ e1', Matrix.mul_one]
  rw [← hk, ← Matrix.mul_assoc, hSW', Matrix.mul_assoc]


end KeylQIT.Covariant

theorem solution {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsChannel T) (hcov : KeylQIT.Covariant.IsCovariant π1 π2 T) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (πt : G →* Matrix.unitaryGroup k ℂ)
      (V : Matrix (n1 × k) n2 ℂ),
      (∀ U : G, V * (π2 U : Matrix n2 n2 ℂ) =
        ((π1 U : Matrix n1 n1 ℂ) ⊗ₖ (πt U : Matrix k k ℂ)) * V) ∧
      KeylQIT.Channels.IsStinespringDilation T V :=
  KeylQIT.Covariant.thm_main π1 π2 T hT hcov
