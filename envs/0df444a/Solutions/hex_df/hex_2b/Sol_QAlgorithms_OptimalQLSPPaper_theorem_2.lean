-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T22:14:57.9141+00:00
-- url     : https://prove2.me/submissions/a3e0d286-2bed-4131-b359-bb940882aaef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Theorems.hex_f8.hex_3b.Thm_QAlgorithms_OptimalQLSPPaper_lemma_14

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace Theorem2Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Basic Matrix, Unitary, Basis-Vector, `permMat`, `condOp`, and `specNorm` Helpers -/

private def eb {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ :=
  Pi.single x (1 : ℂ)

private lemma eb_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    eb x y = if y = x then 1 else 0 := by
  simp [eb, Pi.single_apply]

private lemma mulVec_eb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : ι) :
    (M *ᵥ eb x) y = M y x := by
  simp [eb]

private lemma sum_mulVec_eb_comp {I₁ I₂ J : Type*} [Fintype I₁] [DecidableEq I₁]
    [DecidableEq I₂] [Fintype J]
    (M : Matrix I₁ I₁ ℂ) (i : I₁) (f : I₁ → I₂) (g : J → I₁) (C : J → ℂ)
    (h : M *ᵥ eb i = ∑ j : J, C j • eb (g j)) :
    ∑ y : I₁, M y i • eb (f y) = ∑ j : J, C j • eb (f (g j)) := by
  have hM : ∀ y : I₁, M y i = ∑ j : J, if y = g j then C j else 0 := fun y => by
    have hy := congrFun h y
    rw [mulVec_eb] at hy
    rw [hy, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eb_apply]
  calc ∑ y : I₁, M y i • eb (f y)
      = ∑ y : I₁, (∑ j : J, if y = g j then C j else 0) • eb (f y) := by
          refine Finset.sum_congr rfl fun y _ => by rw [hM y]
    _ = ∑ y : I₁, ∑ j : J, (if y = g j then C j • eb (f y) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
    _ = ∑ j : J, ∑ y : I₁, (if y = g j then C j • eb (f y) else 0) := Finset.sum_comm
    _ = ∑ j : J, C j • eb (f (g j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (g j)]
          · simp
          · intro y _ hy
            simp [hy]
          · intro hj
            exact False.elim (hj (Finset.mem_univ _))

private def permMat {α : Type*} [DecidableEq α] (σ : α ≃ α) : Matrix α α ℂ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

private lemma permMat_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) :
    permMat σ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ y)]
  · by_cases hyz : y = z
    · subst hyz; simp [permMat]
    · have hne : σ y ≠ σ z := fun h => hyz (σ.injective h)
      simp [permMat, hyz, hne]
  · intro x _ hx
    simp [permMat, Matrix.conjTranspose_apply, hx]
  · intro hx
    exact False.elim (hx (Finset.mem_univ _))

private lemma permMat_mulVec_eb {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) (y : α) :
    permMat σ *ᵥ eb y = eb (σ y) := by
  ext x
  rw [mulVec_eb, eb_apply, permMat, Matrix.of_apply]

private lemma permMat_act_ket {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) (x : α) :
    act (permMat σ) (ket x) = ket (σ x) := by
  ext y
  simp only [act, Matrix.mulVec, dotProduct, ket, PiLp.ofLp_single, PiLp.single_apply,
    permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · intro hx
    exact False.elim (hx (Finset.mem_univ _))

private lemma permMat_star {α : Type*} [DecidableEq α] (σ : α ≃ α) :
    star (permMat σ) = permMat σ.symm := by
  ext x y
  simp only [Matrix.star_apply, permMat, Matrix.of_apply]
  by_cases h : y = σ x
  · have h' : x = σ.symm y := by rw [h, Equiv.symm_apply_apply]
    rw [if_pos h, if_pos h', star_one]
  · have h' : x ≠ σ.symm y := fun hx => h (by rw [hx, Equiv.apply_symm_apply])
    rw [if_neg h, if_neg h', star_zero]

private lemma permMat_refl {α : Type*} [DecidableEq α] :
    permMat (Equiv.refl α) = (1 : Matrix α α ℂ) := by
  ext x y
  by_cases h : x = y <;> simp [permMat, Matrix.one_apply, h]

private lemma permMat_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (σ : Equiv.Perm κ) :
    (permMat σ).submatrix e e = permMat (e.trans (σ.trans e.symm)) := by
  ext x y
  simp only [Matrix.submatrix_apply, permMat, Matrix.of_apply, Equiv.trans_apply]
  by_cases h : e x = σ (e y) <;> simp [h, Equiv.eq_symm_apply]

private lemma kronecker_apply' {l m n p R : Type*} [Mul R]
    (A : Matrix l m R) (B : Matrix n p R) (i : l × n) (j : m × p) :
    Matrix.kronecker A B i j = A i.1 j.1 * B i.2 j.2 :=
  Matrix.kroneckerMap_apply (· * ·) A B i j

private lemma kronecker_permMat_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) :
    Matrix.kronecker (permMat σ) (1 : Matrix β β ℂ) =
      permMat (Equiv.prodCongr σ (Equiv.refl β)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [kronecker_apply', permMat, Matrix.of_apply, Matrix.one_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases ha : a₁ = σ a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

private def ctlPerm {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (Bool × α) where
  toFun p := if p.1 then (true, σ p.2) else (false, p.2)
  invFun p := if p.1 then (true, σ.symm p.2) else (false, p.2)
  left_inv p := by rcases p with ⟨b, a⟩; cases b <;> simp
  right_inv p := by rcases p with ⟨b, a⟩; cases b <;> simp

private lemma controlled_permMat {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    controlled (permMat σ) = permMat (ctlPerm σ) := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [controlled, permMat, ctlPerm, Matrix.one_apply]

private lemma submatrix_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ}
    (hM : M ∈ Matrix.unitaryGroup κ ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, show (M.submatrix e e)ᴴ = Mᴴ.submatrix e e from rfl,
    Matrix.submatrix_mul_equiv M Mᴴ e e e, ← Matrix.star_eq_conjTranspose, hM,
    Matrix.submatrix_one_equiv]

private lemma controlled_mem_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    controlled U ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨a, x⟩
  rcases q with ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · cases a
      · simp [controlled, Matrix.star_apply, Matrix.one_apply]
      · have hU' : (U * star U) x y = (1 : Matrix κ κ ℂ) x y := by rw [hU]
        simpa [controlled, Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply] using hU'
    · intro c _ hca
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [controlled, Matrix.star_apply, hca.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  · simp only [Prod.mk.injEq, hab, false_and, if_false]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hca : a = c
    · subst hca
      simp [controlled, Matrix.star_apply, Ne.symm hab]
    · simp [controlled, hca]

private lemma kronecker_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    Matrix.kronecker U V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  have hstar : star (Matrix.kronecker U V) = Matrix.kronecker (star U) (star V) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Matrix.star_apply]
  have hmul : Matrix.kronecker U V * Matrix.kronecker (star U) (star V) =
      Matrix.kronecker (U * star U) (V * star V) :=
    (Matrix.mul_kronecker_mul U (star U) V (star V)).symm
  rw [hstar, hmul, hU, hV]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]

private lemma kronecker_mul_one {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (X Y : Matrix α α ℂ) :
    Matrix.kronecker (X * Y) (1 : Matrix γ γ ℂ) =
      Matrix.kronecker X (1 : Matrix γ γ ℂ) * Matrix.kronecker Y (1 : Matrix γ γ ℂ) := by
  simpa [Matrix.one_mul] using
    Matrix.mul_kronecker_mul X Y (1 : Matrix γ γ ℂ) (1 : Matrix γ γ ℂ)

private lemma kronecker_one_star {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (X : Matrix α α ℂ) :
    star (Matrix.kronecker X (1 : Matrix γ γ ℂ)) =
      Matrix.kronecker (star X) (1 : Matrix γ γ ℂ) := by
  ext ⟨a₁, g₁⟩ ⟨a₂, g₂⟩
  simp only [Matrix.star_apply, kronecker_apply']
  by_cases hg : g₁ = g₂
  · subst hg; simp
  · simp [hg, Ne.symm hg]

private lemma controlled_mul_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Y : Matrix κ κ ℂ) :
    controlled (X * Y) = controlled X * controlled Y := by
  ext ⟨a₁, p₁⟩ ⟨a₂, p₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · cases a₁
      · simp [controlled, Matrix.mul_apply, Matrix.one_apply]
      · simp [controlled, Matrix.mul_apply]
    · intro b _ hba
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [controlled, hba.symm]
    · intro ha1; exact False.elim (ha1 (Finset.mem_univ _))
  · simp only [controlled, Matrix.of_apply, ha, if_false]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hba : a₁ = b
    · subst hba; simp [ha]
    · simp [hba]

private lemma controlled_star {κ : Type*} [DecidableEq κ] (M : Matrix κ κ ℂ) :
    controlled (star M) = star (controlled M) := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  cases a₁ <;> cases a₂
  · by_cases hx : x₁ = x₂
    · simp [controlled, Matrix.star_apply, Matrix.one_apply, hx]
    · simp [controlled, Matrix.star_apply, Matrix.one_apply, hx, Ne.symm hx]
  · simp [controlled, Matrix.star_apply]
  · simp [controlled, Matrix.star_apply]
  · simp [controlled, Matrix.star_apply]

private lemma kronecker_one_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    Matrix.kronecker (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
    simp [Matrix.one_apply, ha, hb]

private lemma controlled_one {κ : Type*} [DecidableEq κ] :
    controlled (1 : Matrix κ κ ℂ) = 1 := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  cases b₁ <;> cases b₂ <;> by_cases hx : x₁ = x₂ <;>
    simp [controlled, Matrix.one_apply, hx]

private def condOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if cond p.1 then U p.2 q.2 else (1 : Matrix ι ι ℂ) p.2 q.2) else 0

private lemma condOp_mem_unitary {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (cond : α → Bool) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    condOp cond U ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨a, x⟩
  rcases q with ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · by_cases hc : cond a
      · have hU' : (U * star U) x y = (1 : Matrix ι ι ℂ) x y := by rw [hU]
        simpa [condOp, Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply, hc] using hU'
      · simp [condOp, Matrix.star_apply, Matrix.one_apply, hc]
    · intro c _ hca
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [condOp, Matrix.star_apply, hca.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  · simp only [Prod.mk.injEq, hab, false_and, if_false]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hca : a = c
    · subst hca
      simp [condOp, Matrix.star_apply, Ne.symm hab]
    · simp [condOp, hca]

private lemma condOp_star {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) :
    star (condOp cond U) = condOp cond (star U) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    by_cases hc : cond a
    · simp [condOp, Matrix.star_apply, hc]
    · by_cases hxy : x = y
      · subst hxy; simp [condOp, Matrix.star_apply, hc]
      · simp [condOp, Matrix.star_apply, hc, Matrix.one_apply, hxy, Ne.symm hxy]
  · simp [condOp, Matrix.star_apply, hab, Ne.symm hab]

private lemma condOp_kronecker_one {α ι γ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq γ]
    (cond : α → Bool) (U : Matrix ι ι ℂ) :
    Matrix.kronecker (condOp cond U) (1 : Matrix γ γ ℂ) =
      (condOp cond (Matrix.kronecker U (1 : Matrix γ γ ℂ))).submatrix
        (Equiv.prodAssoc α ι γ) (Equiv.prodAssoc α ι γ) := by
  ext ⟨⟨a₁, x₁⟩, g₁⟩ ⟨⟨a₂, x₂⟩, g₂⟩
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hc : cond a₁ <;> by_cases hx : x₁ = x₂ <;> by_cases hg : g₁ = g₂ <;>
      simp [condOp, Matrix.one_apply, hc, hx, hg]
  · simp [condOp, ha]

private lemma controlled_condOp {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (cond : α → Bool) (U : Matrix ι ι ℂ) :
    controlled (condOp cond U) =
      (condOp (fun p : Bool × α => p.1 && cond p.2) U).submatrix
        (Equiv.prodAssoc Bool α ι).symm (Equiv.prodAssoc Bool α ι).symm := by
  ext ⟨c₁, a₁, x₁⟩ ⟨c₂, a₂, x₂⟩
  by_cases hc : c₁ = c₂ <;> by_cases ha : a₁ = a₂
  · subst hc; subst ha
    cases c₁ <;> by_cases hca : cond a₁ <;>
      simp [controlled, condOp, Matrix.one_apply, hca]
  · subst hc; cases c₁ <;> simp [controlled, condOp, Matrix.one_apply, ha]
  · simp [controlled, condOp, hc]
  · simp [controlled, condOp, hc]

private lemma condOp_act_ket {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (cond : α → Bool) (U : Matrix ι ι ℂ) (a : α) (x : ι) :
    act (condOp cond U) (ket (a, x)) =
      if cond a then WithLp.toLp 2 (fun p : α × ι => if p.1 = a then act U (ket x) p.2 else 0)
      else ket (a, x) := by
  ext ⟨b, y⟩
  simp only [act, Matrix.mulVec, dotProduct, ket, PiLp.ofLp_single]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · by_cases hc : cond a <;> by_cases hba : b = a
    · subst hba
      simp only [hc, ↓reduceIte, condOp, Matrix.of_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))
      · intro z _ hz; simp [hz]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    · simp only [hc, ↓reduceIte, hba, condOp, Matrix.of_apply, zero_mul,
        Finset.sum_const_zero]
    · subst hba
      simp only [hc, Bool.false_eq_true, ↓reduceIte, PiLp.single_apply, Prod.mk.injEq, true_and,
        condOp, Matrix.of_apply]
      rw [Finset.sum_eq_single x]
      · by_cases hy : y = x <;> simp [Matrix.one_apply, hy]
      · intro z _ hz; simp [hz]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, PiLp.single_apply, Prod.mk.injEq, hba,
        false_and, condOp, Matrix.of_apply, zero_mul, Finset.sum_const_zero]
  · intro c _ hca
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [hca]
  · intro ha
    exact False.elim (ha (Finset.mem_univ _))

private lemma act_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    act (M.submatrix e e) ψ y =
      act M (WithLp.toLp 2 fun k => ψ (e.symm k)) (e y) := by
  simp only [act, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma act_submatrix_ket {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℂ) (x₁ x₂ : ι)
    (h : act M (ket (e x₁)) = ket (e x₂)) :
    act (M.submatrix e e) (ket x₁) = ket x₂ := by
  ext y
  rw [act_submatrix]
  have hket : (WithLp.toLp 2 fun k : κ => (ket x₁ : EuclideanSpace ℂ ι) (e.symm k)) =
      ket (e x₁) := by
    ext k
    simp only [ket, PiLp.single_apply]
    by_cases hk : e.symm k = x₁
    · have hk' : k = e x₁ := by rw [← hk, Equiv.apply_symm_apply]
      simp [hk']
    · have hk' : k ≠ e x₁ := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hk, hk']
  rw [hket, h]
  simp only [ket, PiLp.single_apply]
  by_cases hy : y = x₂
  · subst hy; simp
  · have hy' : e y ≠ e x₂ := fun h => hy (e.injective h)
    simp [hy, hy']

private lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

private lemma ket_pair_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (v : EuclideanSpace ℂ β) (h : v = ket b) :
    WithLp.toLp 2 (fun p : α × β => if p.1 = a then v p.2 else 0) = ket (a, b) := by
  ext ⟨x, y⟩
  rw [h]
  simp only [ket, PiLp.single_apply, Prod.mk.injEq]
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

private lemma specNorm_le_of_mulVec_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ n,
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)‖ ≤ C * ‖x‖) :
    specNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma specNorm_submatrix_inj_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α ↪ β) (E : Matrix β β ℂ) :
    specNorm (E.submatrix f f) ≤ specNorm E := by
  refine specNorm_le_of_mulVec_bound _ (norm_nonneg E) fun x => ?_
  let xLift : EuclideanSpace ℂ β :=
    WithLp.toLp 2 fun b => ∑ a : α, if f a = b then x a else 0
  have hxLift_apply : ∀ a : α, xLift (f a) = x a := fun a => by
    change (∑ a' : α, if f a' = f a then x a' else 0) = x a
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      simp [f.injective.ne ha']
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  have hxLift_zero : ∀ b : β, b ∉ Finset.univ.image f → xLift b = 0 := fun b hb => by
    change (∑ a : α, if f a = b then x a else 0) = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
    simp [hne]
  have hx_norm_sq : ‖xLift‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ b : β, ‖xLift b‖ ^ 2 =
        (∑ b ∈ Finset.univ.image f, ‖xLift b‖ ^ 2) +
          ∑ b ∈ Finset.univ \ Finset.univ.image f, ‖xLift b‖ ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image f))]
      exact add_comm _ _
    have hrest : ∑ b ∈ Finset.univ \ Finset.univ.image f, ‖xLift b‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_sdiff] at hb
      simp [hxLift_zero b hb.2]
    rw [hsplit, hrest, add_zero, Finset.sum_image (fun a₁ _ a₂ _ h => f.injective h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hxLift_apply a]
  have hx_norm : ‖xLift‖ = ‖x‖ := by nlinarith [norm_nonneg xLift, norm_nonneg x]
  have hmulVec : ∀ i : α,
      (E.submatrix f f *ᵥ WithLp.ofLp x) i = (E *ᵥ WithLp.ofLp xLift) (f i) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsum : ∑ b : β, E (f i) b * xLift b =
        (∑ b ∈ Finset.univ.image f, E (f i) b * xLift b) +
          ∑ b ∈ Finset.univ \ Finset.univ.image f, E (f i) b * xLift b := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image f))]
      exact add_comm _ _
    have hrest : ∑ b ∈ Finset.univ \ Finset.univ.image f, E (f i) b * xLift b = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_sdiff] at hb
      simp [hxLift_zero b hb.2]
    rw [hsum, hrest, add_zero, Finset.sum_image (fun a₁ _ a₂ _ h => f.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxLift_apply j]
  have hy_sq : ‖(WithLp.toLp 2 (E.submatrix f f *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ α)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrew : ∑ i : α, ‖(E.submatrix f f *ᵥ WithLp.ofLp x) i‖ ^ 2 =
        ∑ b ∈ Finset.univ.image f, ‖(E *ᵥ WithLp.ofLp xLift) b‖ ^ 2 := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => f.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmulVec i]
    change ∑ i : α, ‖(E.submatrix f f *ᵥ WithLp.ofLp x) i‖ ^ 2 ≤
      ∑ b : β, ‖(E *ᵥ WithLp.ofLp xLift) b‖ ^ 2
    rw [hrew]
    exact Finset.sum_le_univ_sum_of_nonneg (fun b => sq_nonneg _)
  have hy_le : ‖(WithLp.toLp 2 (E.submatrix f f *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ α)‖ ≤
      ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ := by
    by_contra hlt
    push Not at hlt
    have : ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ ^ 2 <
        ‖(WithLp.toLp 2 (E.submatrix f f *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ α)‖ ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)]
    linarith
  have hE := E.l2_opNorm_mulVec xLift
  change ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ ≤ specNorm E * ‖xLift‖ at hE
  rw [hx_norm] at hE
  exact le_trans hy_le hE

private lemma specNorm_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 ≤ r) (X : Matrix ι ι ℂ) :
    specNorm ((r : ℂ) • X) = r * specNorm X := by
  change ‖(r : ℂ) • X‖ = r * ‖X‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-! ## Section 2: The Block Matrix `K_H = (1/2) [[0, I], [I, -H]]` -/

private def e2N (N : ℕ) : Fin (2 * N) ≃ Bool × Fin N where
  toFun x := if h : x.val < N then (false, ⟨x.val, h⟩) else (true, ⟨x.val - N, by omega⟩)
  invFun p := match p with
    | (false, i) => ⟨i.val, by omega⟩
    | (true, i) => ⟨N + i.val, by omega⟩
  left_inv x := by
    dsimp
    by_cases h : x.val < N
    · rw [dif_pos h]
    · rw [dif_neg h]; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨b, i⟩
    cases b <;> dsimp
    · rw [dif_pos i.isLt]
    · rw [dif_neg (by omega)]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private def KHBlock {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun p q => match p.1, q.1 with
    | false, false => 0
    | false, true => if p.2 = q.2 then (2⁻¹ : ℂ) else 0
    | true, false => if p.2 = q.2 then (2⁻¹ : ℂ) else 0
    | true, true => -(2⁻¹ : ℂ) * H p.2 q.2

private def KH {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  (KHBlock H).submatrix (e2N N) (e2N N)

private def KHInvBlock {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun p q => match p.1, q.1 with
    | false, false => (2 : ℂ) * H p.2 q.2
    | false, true => if p.2 = q.2 then (2 : ℂ) else 0
    | true, false => if p.2 = q.2 then (2 : ℂ) else 0
    | true, true => 0

private lemma KH_isHermitian {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    (KH H).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, KH, Matrix.submatrix_apply, KHBlock, Matrix.of_apply]
  have hHij : star (H (e2N N y).2 (e2N N x).2) = H (e2N N x).2 (e2N N y).2 := by
    have h := congrFun (congrFun hH.eq (e2N N x).2) (e2N N y).2
    simpa [Matrix.conjTranspose_apply] using h
  have hhalf : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    apply Complex.ext <;> simp
  cases h1 : (e2N N x).1 <;> cases h2 : (e2N N y).1
  · simp
  · by_cases hxy : (e2N N x).2 = (e2N N y).2
    · simp [hxy, hhalf]
    · simp [hxy, Ne.symm hxy]
  · by_cases hxy : (e2N N x).2 = (e2N N y).2
    · simp [hxy, hhalf]
    · simp [hxy, Ne.symm hxy]
  · simp only [star_mul, star_neg, hHij, hhalf]
    ring

private lemma KH_isUnit_and_inv {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit (KH H) ∧ (KH H)⁻¹ = (KHInvBlock H).submatrix (e2N N) (e2N N) := by
  let B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := (KHInvBlock H).submatrix (e2N N) (e2N N)
  have hmul : KHBlock H * KHInvBlock H = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
    cases a <;> cases b
    · simp only [KHBlock, KHInvBlock, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Prod.mk.injEq, true_and]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · simp [KHBlock, KHInvBlock, Matrix.of_apply]
    · simp only [KHBlock, KHInvBlock, Matrix.of_apply, Prod.mk.injEq, Bool.true_eq_false,
        false_and, ↓reduceIte]
      have h1 : (∑ k : Fin N, (if i = k then (2⁻¹ : ℂ) else 0) * (2 * H k j)) = H i j := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]; ring
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
      have h2 : (∑ k : Fin N, -(2⁻¹ : ℂ) * H i k * (if k = j then (2 : ℂ) else 0)) = -H i j := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]; ring
        · intro k _ hkj; simp [hkj]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      rw [h2, h1, neg_add_cancel]
    · simp only [KHBlock, KHInvBlock, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add,
        Prod.mk.injEq, true_and]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hmulL : KHInvBlock H * KHBlock H = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
    cases a <;> cases b
    · simp only [KHBlock, KHInvBlock, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
        Prod.mk.injEq, true_and]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · simp only [KHBlock, KHInvBlock, Matrix.of_apply, Prod.mk.injEq, Bool.false_eq_true,
        false_and, ↓reduceIte]
      have h1 : (∑ k : Fin N, (2 : ℂ) * H i k * (if k = j then (2⁻¹ : ℂ) else 0)) = H i j := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]; ring
        · intro k _ hkj; simp [hkj]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      have h2 : (∑ k : Fin N, (if i = k then (2 : ℂ) else 0) * (-(2⁻¹ : ℂ) * H k j)) = -H i j := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]; ring
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
      rw [h2, h1, neg_add_cancel]
    · simp [KHBlock, KHInvBlock, Matrix.of_apply]
    · simp only [KHBlock, KHInvBlock, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Prod.mk.injEq, true_and]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hR : KH H * B = 1 := by
    dsimp [KH, B]
    rw [Matrix.submatrix_mul_equiv (KHBlock H) (KHInvBlock H) (e2N N) (e2N N) (e2N N), hmul,
      Matrix.submatrix_one_equiv]
  have hL : B * KH H = 1 := by
    dsimp [KH, B]
    rw [Matrix.submatrix_mul_equiv (KHInvBlock H) (KHBlock H) (e2N N) (e2N N) (e2N N), hmulL,
      Matrix.submatrix_one_equiv]
  exact ⟨⟨⟨KH H, B, hR, hL⟩, rfl⟩, Matrix.inv_eq_right_inv hR⟩

private lemma KH_isSparse {N d : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (hsp : IsSparse H d) :
    IsSparse (KH H) (d + 1) := by
  classical
  have hrow : ∀ r : Fin (2 * N), (Finset.univ.filter fun c => KH H r c ≠ 0).card ≤ d + 1 := by
    intro r
    rcases hr : e2N N r with ⟨a, i⟩
    cases a
    · have hsub : (Finset.univ.filter fun c => KH H r c ≠ 0) ⊆
          {(e2N N).symm (true, i)} := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, KH, Matrix.submatrix_apply,
          hr] at hc
        rcases hcq : e2N N c with ⟨b, j⟩
        rw [hcq] at hc
        cases b
        · simp [KHBlock] at hc
        · simp only [KHBlock, Matrix.of_apply] at hc
          by_cases hij : i = j
          · subst hij
            simp only [Finset.mem_singleton]
            rw [← hcq, Equiv.symm_apply_apply]
          · simp [hij] at hc
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Finset.univ.filter fun c => KH H r c ≠ 0) ⊆
          insert ((e2N N).symm (false, i))
            ((Finset.univ.filter fun j => H i j ≠ 0).image fun j => (e2N N).symm (true, j)) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, KH, Matrix.submatrix_apply,
          hr] at hc
        rcases hcq : e2N N c with ⟨b, j⟩
        rw [hcq] at hc
        cases b
        · simp only [KHBlock, Matrix.of_apply] at hc
          by_cases hij : i = j
          · subst hij
            rw [← hcq, Equiv.symm_apply_apply]
            exact Finset.mem_insert_self _ _
          · simp [hij] at hc
        · simp only [KHBlock, Matrix.of_apply, ne_eq, mul_eq_zero, neg_eq_zero, inv_eq_zero,
            OfNat.ofNat_ne_zero, false_or] at hc
          apply Finset.mem_insert_of_mem
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, hc, by rw [← hcq, Equiv.symm_apply_apply]⟩
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_insert_le _ _).trans ?_
      have hle : ((Finset.univ.filter fun j : Fin N => H i j ≠ 0).image
          fun j => (e2N N).symm (true, j)).card ≤ d :=
        Finset.card_image_le.trans (hsp.1 i)
      omega
  refine ⟨hrow, fun c => ?_⟩
  have hcol_eq : (Finset.univ.filter fun r => KH H r c ≠ 0) =
      Finset.univ.filter fun r => KH H c r ≠ 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcr : KH H r c = star (KH H c r) := by
      have h := congrFun (congrFun (KH_isHermitian hH).eq r) c
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hcr, star_ne_zero]
  rw [hcol_eq]
  exact hrow c

private lemma KH_specNorm_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : specNorm H ≤ 1) :
    specNorm (KH H) ≤ 1 := by
  refine specNorm_le_of_mulVec_bound _ zero_le_one fun x => ?_
  set xF : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i => x ((e2N N).symm (false, i))
  set xT : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i => x ((e2N N).symm (true, i))
  have hx_sq : ‖x‖ ^ 2 = ‖xF‖ ^ 2 + ‖xT‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖x ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖x q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  set y : EuclideanSpace ℂ (Fin (2 * N)) := WithLp.toLp 2 (KH H *ᵥ WithLp.ofLp x)
  have hyF : ∀ i : Fin N, y ((e2N N).symm (false, i)) = (2⁻¹ : ℂ) * xT i := by
    intro i
    change (KH H *ᵥ WithLp.ofLp x) ((e2N N).symm (false, i)) = _
    simp only [KH, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← Fintype.sum_equiv (e2N N).symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Equiv.apply_symm_apply]
    have h0 : (∑ j : Fin N, KHBlock H (false, i) (false, j) * x.ofLp ((e2N N).symm (false, j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [KHBlock]
    rw [h0, add_zero, Finset.sum_eq_single i]
    · simp [KHBlock, xT]
    · intro j _ hji; simp [KHBlock, Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hyT : ∀ i : Fin N, y ((e2N N).symm (true, i)) =
      (2⁻¹ : ℂ) * (xF i - (H *ᵥ xT.ofLp) i) := by
    intro i
    change (KH H *ᵥ WithLp.ofLp x) ((e2N N).symm (true, i)) = _
    simp only [KH, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← Fintype.sum_equiv (e2N N).symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Equiv.apply_symm_apply]
    have h1 : (∑ j : Fin N, KHBlock H (true, i) (false, j) * x.ofLp ((e2N N).symm (false, j))) =
        (2⁻¹ : ℂ) * xF i := by
      rw [Finset.sum_eq_single i]
      · simp [KHBlock, xF]
      · intro j _ hji; simp [KHBlock, Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    have h2 : (∑ j : Fin N, KHBlock H (true, i) (true, j) * x.ofLp ((e2N N).symm (true, j))) =
        -(2⁻¹ : ℂ) * (H *ᵥ xT.ofLp) i := by
      simp only [KHBlock, Matrix.of_apply, Matrix.mulVec, dotProduct, xT, mul_assoc, ← Finset.mul_sum]
    dsimp only [Matrix.mulVec, dotProduct] at h2
    rw [h2, h1]
    ring
  let zT : EuclideanSpace ℂ (Fin N) := xF - WithLp.toLp 2 (H *ᵥ xT.ofLp)
  have hzT_norm : ‖zT‖ ≤ ‖xF‖ + ‖xT‖ := by
    have hH_mul : ‖(WithLp.toLp 2 (H *ᵥ xT.ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ 1 * ‖xT‖ :=
      (H.l2_opNorm_mulVec xT).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    calc ‖zT‖ ≤ ‖xF‖ + ‖(WithLp.toLp 2 (H *ᵥ xT.ofLp) : EuclideanSpace ℂ (Fin N))‖ := norm_sub_le _ _
      _ ≤ ‖xF‖ + ‖xT‖ := by linarith
  have hy_sq : ‖y‖ ^ 2 = (4⁻¹ : ℝ) * ‖xT‖ ^ 2 + (4⁻¹ : ℝ) * ‖zT‖ ^ 2 := by
    conv_lhs => rw [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖y ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖y q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hsumF : (∑ i : Fin N, ‖y ((e2N N).symm (false, i))‖ ^ 2) = (4⁻¹ : ℝ) * ‖xT‖ ^ 2 := by
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyF i, norm_mul, mul_pow]
      have h2inv : ‖(2⁻¹ : ℂ)‖ ^ 2 = (4⁻¹ : ℝ) := by norm_num
      rw [h2inv]
    have hsumT : (∑ i : Fin N, ‖y ((e2N N).symm (true, i))‖ ^ 2) = (4⁻¹ : ℝ) * ‖zT‖ ^ 2 := by
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyT i, norm_mul, mul_pow]
      have h2inv : ‖(2⁻¹ : ℂ)‖ ^ 2 = (4⁻¹ : ℝ) := by norm_num
      rw [h2inv]
      rfl
    rw [hsumF, hsumT]
  have hzT_sq : ‖zT‖ ^ 2 ≤ (‖xF‖ + ‖xT‖) ^ 2 := by
    nlinarith [norm_nonneg zT, norm_nonneg xF, norm_nonneg xT, hzT_norm]
  have hy_le_sq : ‖y‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
    have h1 : (‖xF‖ + ‖xT‖) ^ 2 ≤ 2 * (‖xF‖ ^ 2 + ‖xT‖ ^ 2) := by
      nlinarith [sq_nonneg (‖xF‖ - ‖xT‖)]
    nlinarith [hy_sq, hzT_sq, hx_sq, sq_nonneg ‖xF‖, sq_nonneg ‖xT‖]
  nlinarith [norm_nonneg y, norm_nonneg x]

private lemma KH_inv_specNorm_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : specNorm H ≤ 1) :
    specNorm (KH H)⁻¹ ≤ 4 := by
  rw [(KH_isUnit_and_inv H).2]
  refine specNorm_le_of_mulVec_bound _ (by norm_num) fun x => ?_
  set xF : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i => x ((e2N N).symm (false, i))
  set xT : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i => x ((e2N N).symm (true, i))
  have hx_sq : ‖x‖ ^ 2 = ‖xF‖ ^ 2 + ‖xT‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖x ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖x q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  set y : EuclideanSpace ℂ (Fin (2 * N)) :=
    WithLp.toLp 2 ((KHInvBlock H).submatrix (e2N N) (e2N N) *ᵥ WithLp.ofLp x)
  have hyF : ∀ i : Fin N, y ((e2N N).symm (false, i)) =
      (2 : ℂ) * ((H *ᵥ xF.ofLp) i + xT i) := by
    intro i
    change ((KHInvBlock H).submatrix (e2N N) (e2N N) *ᵥ WithLp.ofLp x) ((e2N N).symm (false, i)) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← Fintype.sum_equiv (e2N N).symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Equiv.apply_symm_apply]
    have h1 : (∑ j : Fin N, KHInvBlock H (false, i) (false, j) * x.ofLp ((e2N N).symm (false, j))) =
        (2 : ℂ) * (H *ᵥ xF.ofLp) i := by
      simp only [KHInvBlock, Matrix.of_apply, Matrix.mulVec, dotProduct, xF, mul_assoc, ← Finset.mul_sum]
    have h2 : (∑ j : Fin N, KHInvBlock H (false, i) (true, j) * x.ofLp ((e2N N).symm (true, j))) =
        (2 : ℂ) * xT i := by
      rw [Finset.sum_eq_single i]
      · simp [KHInvBlock, xT]
      · intro j _ hji; simp [KHInvBlock, Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    dsimp only [Matrix.mulVec, dotProduct] at h1
    rw [h2, h1]
    ring
  have hyT : ∀ i : Fin N, y ((e2N N).symm (true, i)) = (2 : ℂ) * xF i := by
    intro i
    change ((KHInvBlock H).submatrix (e2N N) (e2N N) *ᵥ WithLp.ofLp x) ((e2N N).symm (true, i)) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← Fintype.sum_equiv (e2N N).symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Equiv.apply_symm_apply]
    have h2 : (∑ j : Fin N, KHInvBlock H (true, i) (true, j) * x.ofLp ((e2N N).symm (true, j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [KHInvBlock]
    rw [h2, zero_add, Finset.sum_eq_single i]
    · simp [KHInvBlock, xF]
    · intro j _ hji; simp [KHInvBlock, Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  let zF : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (H *ᵥ xF.ofLp) + xT
  have hzF_norm : ‖zF‖ ≤ ‖xF‖ + ‖xT‖ := by
    have hH_mul : ‖(WithLp.toLp 2 (H *ᵥ xF.ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ 1 * ‖xF‖ :=
      (H.l2_opNorm_mulVec xF).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    calc ‖zF‖ ≤ ‖(WithLp.toLp 2 (H *ᵥ xF.ofLp) : EuclideanSpace ℂ (Fin N))‖ + ‖xT‖ := norm_add_le _ _
      _ ≤ ‖xF‖ + ‖xT‖ := by linarith
  have hy_sq : ‖y‖ ^ 2 = 4 * ‖zF‖ ^ 2 + 4 * ‖xF‖ ^ 2 := by
    conv_lhs => rw [EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (e2N N).symm
        (fun p : Bool × Fin N => ‖y ((e2N N).symm p)‖ ^ 2)
        (fun q : Fin (2 * N) => ‖y q‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hsumF : (∑ i : Fin N, ‖y ((e2N N).symm (false, i))‖ ^ 2) = 4 * ‖zF‖ ^ 2 := by
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyF i, norm_mul, mul_pow]
      have h2 : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
      rw [h2]
      rfl
    have hsumT : (∑ i : Fin N, ‖y ((e2N N).symm (true, i))‖ ^ 2) = 4 * ‖xF‖ ^ 2 := by
      conv_rhs => rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyT i, norm_mul, mul_pow]
      have h2 : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
      rw [h2]
    rw [hsumF, hsumT]
  have hzF_sq : ‖zF‖ ^ 2 ≤ (‖xF‖ + ‖xT‖) ^ 2 := by
    nlinarith [norm_nonneg zF, norm_nonneg xF, norm_nonneg xT, hzF_norm]
  have hy_le_sq : ‖y‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
    have h1 : (‖xF‖ + ‖xT‖) ^ 2 ≤ 2 * (‖xF‖ ^ 2 + ‖xT‖ ^ 2) := by
      nlinarith [sq_nonneg (‖xF‖ - ‖xT‖)]
    nlinarith [hy_sq, hzF_sq, hx_sq, sq_nonneg ‖xF‖, sq_nonneg ‖xT‖]
  nlinarith [norm_nonneg y, norm_nonneg x]

private lemma KH_inv_topLeft {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    (KH H)⁻¹.submatrix (fun i : Fin N => (e2N N).symm (false, i))
        (fun i : Fin N => (e2N N).symm (false, i)) =
      (2 : ℂ) • H := by
  rw [(KH_isUnit_and_inv H).2]
  ext i j
  simp [Matrix.submatrix_apply, KHInvBlock]

/-! ## Section 3: Bit Bijections and Simulated Oracles `simO0`, `simO1`, `simO` -/

private lemma clog_two_mul (N : ℕ) (hN : 0 < N) : Nat.clog 2 (2 * N) = Nat.clog 2 N + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) N
    rw [pow_succ']
    omega
  · change Nat.clog 2 N < Nat.clog 2 (2 * N)
    rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
    by_cases h1 : N = 1
    · subst h1; norm_num
    · have hlt : 1 ≤ Nat.clog 2 N := by
        by_contra h0
        have h0' : Nat.clog 2 N = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N
        rw [h0', pow_zero] at hle
        omega
      have hprev : Nat.clog 2 N - 1 < Nat.clog 2 N := by omega
      have hp := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hprev
      have hpow : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hlt]
      omega

private def qCast {a b : ℕ} (h : a = b) : Qubits a ≃ Qubits b :=
  Equiv.piCongrLeft' (fun _ => Bool) (finCongr h)

private lemma bitsToNat_qCast {a b : ℕ} (h : a = b) (z : Qubits a) :
    bitsToNat (qCast h z) = bitsToNat z := by
  subst h
  rfl

private lemma bitsToNat_natToBits {m k : ℕ} (hk : k < 2 ^ m) :
    bitsToNat (natToBits m k) = k := by
  rw [← bitsEquivFin_apply, natToBits, Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt hk

private lemma natToBits_bitsToNat_local {q : ℕ} (z : Qubits q) : natToBits q (bitsToNat z) = z := by
  have h := (bitsEquivFin q z).isLt
  rw [bitsEquivFin_apply] at h
  unfold natToBits
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [bitsEquivFin_apply, Nat.mod_eq_of_lt h]

private lemma bitsToNat_lt_two_pow {q : ℕ} (z : Qubits q) : bitsToNat z < 2 ^ q := by
  rw [← bitsEquivFin_apply]
  exact (bitsEquivFin q z).isLt

private lemma bitsEquivFin_qCast_natToBits {a b k : ℕ} (h : a = b) (hk : k < 2 ^ b) :
    bitsEquivFin b (qCast h (natToBits a k)) = ⟨k, hk⟩ := by
  apply Fin.ext
  rw [bitsEquivFin_apply, bitsToNat_qCast, bitsToNat_natToBits (h ▸ hk)]

private def perm2NToFun (N n : ℕ) (hN_le : N ≤ 2 ^ n) (x : Fin (2 ^ (n + 1))) : Bool × Fin (2 ^ n) :=
  have hx : x.val < 2 * 2 ^ n := by simpa [pow_succ'] using x.isLt
  if h1 : x.val < N then (false, ⟨x.val, by omega⟩)
  else if h2 : x.val < 2 * N then (true, ⟨x.val - N, by omega⟩)
  else if h3 : x.val - 2 * N < 2 ^ n - N then (false, ⟨N + (x.val - 2 * N), by omega⟩)
  else (true, ⟨N + ((x.val - 2 * N) - (2 ^ n - N)), by omega⟩)

private def perm2NInvFun (N n : ℕ) (hN_le : N ≤ 2 ^ n) (p : Bool × Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := (pow_succ' 2 n).symm
  have hp : p.2.val < 2 ^ n := p.2.isLt
  if h : p.2.val < N then
    if p.1 then ⟨N + p.2.val, by omega⟩ else ⟨p.2.val, by omega⟩
  else
    if p.1 then ⟨2 * N + (2 ^ n - N) + (p.2.val - N), by omega⟩ else ⟨2 * N + (p.2.val - N), by omega⟩

private def perm2N (N n : ℕ) (hN_le : N ≤ 2 ^ n) : Fin (2 ^ (n + 1)) ≃ Bool × Fin (2 ^ n) where
  toFun := perm2NToFun N n hN_le
  invFun := perm2NInvFun N n hN_le
  left_inv x := by
    rcases x with ⟨xv, hxv⟩
    have hx : xv < 2 * 2 ^ n := by simpa [pow_succ'] using hxv
    dsimp [perm2NToFun, perm2NInvFun]
    by_cases h1 : xv < N
    · rw [dif_pos h1]; simp [h1]
    · rw [dif_neg h1]
      by_cases h2 : xv < 2 * N
      · rw [dif_pos h2]; simp [show xv - N < N by omega]; omega
      · rw [dif_neg h2]
        by_cases h3 : xv - 2 * N < 2 ^ n - N
        · rw [dif_pos h3]; simp [show ¬ N + (xv - 2 * N) < N by omega]; omega
        · rw [dif_neg h3]; simp [show ¬ N + (xv - 2 * N - (2 ^ n - N)) < N by omega]; omega
  right_inv p := by
    rcases p with ⟨b, ⟨yv, hyv⟩⟩
    dsimp [perm2NToFun, perm2NInvFun]
    by_cases h1 : yv < N
    · rw [dif_pos h1]
      cases b <;> dsimp
      · rw [dif_pos h1]
      · rw [dif_neg (by omega), dif_pos (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · rw [dif_neg h1]
      cases b <;> dsimp
      · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private def piHalf {N : ℕ} (hN : 0 < N) :
    Qubits (Nat.clog 2 (2 * N)) ≃ Bool × Qubits (Nat.clog 2 N) :=
  (qCast (clog_two_mul N hN)).trans
    ((bitsEquivFin (Nat.clog 2 N + 1)).trans
      ((perm2N N (Nat.clog 2 N) (Nat.le_pow_clog (by norm_num) N)).trans
        (Equiv.prodCongr (Equiv.refl Bool) (bitsEquivFin (Nat.clog 2 N)).symm)))

private lemma piHalf_natToBits {N : ℕ} (hN : 0 < N) (j : Fin (2 * N)) :
    piHalf hN (natToBits (Nat.clog 2 (2 * N)) j.val) =
      ((e2N N j).1, natToBits (Nat.clog 2 N) (e2N N j).2.val) := by
  have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hj_lt : j.val < 2 ^ (Nat.clog 2 N + 1) := by
    rw [pow_succ']
    omega
  simp only [piHalf, Equiv.trans_apply, Equiv.prodCongr_apply,
    bitsEquivFin_qCast_natToBits (clog_two_mul N hN) hj_lt]
  dsimp [perm2N, perm2NToFun, e2N]
  by_cases h : j.val < N
  · rw [dif_pos h, dif_pos h]
    simp [natToBits, Nat.mod_eq_of_lt (lt_of_lt_of_le h hN_pow)]
  · rw [dif_neg h, dif_pos j.isLt, dif_neg h]
    have hjN : j.val - N < 2 ^ Nat.clog 2 N := by omega
    simp [natToBits, Nat.mod_eq_of_lt hjN]

private def swapPairsEquiv (α₁ β₁ α₂ β₂ : Type*) :
    (α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def e0Equiv {N : ℕ} (hN : 0 < N) :
    Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) ≃
      (Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N) :=
  (qubitsAppendEquiv (Nat.clog 2 (2 * N)) (Nat.clog 2 (2 * N))).trans
    ((Equiv.prodCongr (piHalf hN) (piHalf hN)).trans
      ((swapPairsEquiv Bool _ Bool _).trans
        (Equiv.prodCongr (Equiv.refl (Bool × Bool))
          (qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm)))

private lemma e0Equiv_append_natToBits {N : ℕ} (hN : 0 < N) (r c : Fin (2 * N)) :
    e0Equiv hN (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) =
      (((e2N N r).1, (e2N N c).1),
        Fin.append (natToBits (Nat.clog 2 N) (e2N N r).2.val)
          (natToBits (Nat.clog 2 N) (e2N N c).2.val)) := by
  simp only [e0Equiv, Equiv.trans_apply, Equiv.prodCongr_apply, swapPairsEquiv]
  have h1 : qubitsAppendEquiv (Nat.clog 2 (2 * N)) (Nat.clog 2 (2 * N))
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) =
      (natToBits (Nat.clog 2 (2 * N)) r.val, natToBits (Nat.clog 2 (2 * N)) c.val) :=
    (qubitsAppendEquiv (Nat.clog 2 (2 * N)) (Nat.clog 2 (2 * N))).apply_symm_apply
      (natToBits (Nat.clog 2 (2 * N)) r.val, natToBits (Nat.clog 2 (2 * N)) c.val)
  rw [h1, Prod.map_apply]
  dsimp [swapPairsEquiv]
  rw [piHalf_natToBits hN r, piHalf_natToBits hN c]
  rfl

private def headTail2Equiv (m : ℕ) : Qubits (m + 2) ≃ (Bool × Bool) × Qubits m where
  toFun z := ((z 0, (Fin.tail z) 0), Fin.tail (Fin.tail z))
  invFun p := Fin.cons p.1.1 (Fin.cons p.1.2 p.2)
  left_inv z := by
    dsimp only
    rw [Fin.cons_self_tail (Fin.tail z), Fin.cons_self_tail z]
  right_inv p := by
    rcases p with ⟨⟨b0, b1⟩, z⟩
    dsimp only
    ext <;> simp

private def e1Equiv2 {N : ℕ} (hN : 0 < N) (b : ℕ) :
    Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 2)) ≃
      (Bool × Bool × Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N + b) :=
  (qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 2)).trans
    ((Equiv.prodCongr (e0Equiv hN) (headTail2Equiv b)).trans
      ((swapPairsEquiv (Bool × Bool) _ (Bool × Bool) _).trans
        (Equiv.prodCongr
          ⟨fun p => (p.1.1, p.1.2, p.2.1, p.2.2), fun q => ((q.1, q.2.1), (q.2.2.1, q.2.2.2)),
            fun _ => rfl, fun _ => rfl⟩
          (qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm)))

private lemma e1Equiv2_append {N : ℕ} (hN : 0 < N) (b : ℕ) (r c : Fin (2 * N))
    (t0 t1 : Bool) (z : Qubits b) :
    e1Equiv2 hN b (Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons t0 (Fin.cons t1 z))) =
      (((e2N N r).1, (e2N N c).1, t0, t1),
        Fin.append (Fin.append (natToBits (Nat.clog 2 N) (e2N N r).2.val)
          (natToBits (Nat.clog 2 N) (e2N N c).2.val)) z) := by
  simp only [e1Equiv2, Equiv.trans_apply, Equiv.prodCongr_apply]
  have h1 : qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 2)
      (Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons t0 (Fin.cons t1 z))) =
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val), Fin.cons t0 (Fin.cons t1 z)) :=
    (qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 2)).apply_symm_apply
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val) (natToBits (Nat.clog 2 (2 * N)) c.val),
        Fin.cons t0 (Fin.cons t1 z))
  rw [h1]
  dsimp [swapPairsEquiv, headTail2Equiv]
  rw [e0Equiv_append_natToBits hN r c, Fin.cons_zero, Fin.tail_cons, Fin.cons_zero, Fin.tail_cons]
  rfl

private lemma fin_cons_add_fin_cons {b : ℕ} (z₀ c₀ : Bool) (z c : Qubits b) :
    Fin.cons (α := fun _ => Bool) z₀ z + Fin.cons (α := fun _ => Bool) c₀ c =
      Fin.cons (α := fun _ => Bool) (xor z₀ c₀) (z + c) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · cases z₀ <;> cases c₀ <;> rfl
  · intro j
    simp [Fin.cons_succ]

/-! ### Row-location Oracle `simO0` for `K_H` -/

private def split2N (n : ℕ) :
    (Bool × Bool) × Qubits (n + n) ≃ (Bool × Qubits n) × (Bool × Qubits n) where
  toFun p := ((p.1.1, (qubitsAppendEquiv n n p.2).1), (p.1.2, (qubitsAppendEquiv n n p.2).2))
  invFun q := ((q.1.1, q.2.1), (qubitsAppendEquiv n n).symm (q.1.2, q.2.2))
  left_inv p := by rcases p with ⟨⟨b1, b2⟩, z⟩; simp
  right_inv q := by rcases q with ⟨⟨b1, z1⟩, ⟨b2, z2⟩⟩; simp

private def swapPre (N d : ℕ) : Equiv.Perm (Bool × Qubits (Nat.clog 2 N)) :=
  if d < N then
    Equiv.swap (false, natToBits (Nat.clog 2 N) d) (true, natToBits (Nat.clog 2 N) 0)
  else
    Equiv.refl _

private def addModPerm (N i : ℕ) : Equiv.Perm (Qubits (Nat.clog 2 N)) :=
  let n := Nat.clog 2 N
  { toFun := fun x =>
      if _h : i < N ∧ bitsToNat x < N then natToBits n ((i + bitsToNat x) % N) else x
    invFun := fun x =>
      if _h : i < N ∧ bitsToNat x < N then natToBits n ((N - i + bitsToNat x) % N) else x
    left_inv := fun x => by
      have hN_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by norm_num) N
      dsimp only
      by_cases h : i < N ∧ bitsToNat x < N
      · rw [dif_pos h]
        have hmod : (i + bitsToNat x) % N < N := Nat.mod_lt _ (by omega)
        have hbits : bitsToNat (natToBits n ((i + bitsToNat x) % N)) = (i + bitsToNat x) % N :=
          bitsToNat_natToBits (lt_of_lt_of_le hmod hN_pow)
        rw [dif_pos ⟨h.1, by rw [hbits]; exact hmod⟩, hbits]
        have heq : (N - i + (i + bitsToNat x) % N) % N = bitsToNat x := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show N - i + (i + bitsToNat x) = N + bitsToNat x by omega,
            Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h.2]
        rw [heq, natToBits_bitsToNat_local]
      · rw [dif_neg h, dif_neg h]
    right_inv := fun x => by
      have hN_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by norm_num) N
      dsimp only
      by_cases h : i < N ∧ bitsToNat x < N
      · rw [dif_pos h]
        have hmod : (N - i + bitsToNat x) % N < N := Nat.mod_lt _ (by omega)
        have hbits : bitsToNat (natToBits n ((N - i + bitsToNat x) % N)) = (N - i + bitsToNat x) % N :=
          bitsToNat_natToBits (lt_of_lt_of_le hmod hN_pow)
        rw [dif_pos ⟨h.1, by rw [hbits]; exact hmod⟩, hbits]
        have heq : (i + (N - i + bitsToNat x) % N) % N = bitsToNat x := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i + (N - i + bitsToNat x) = N + bitsToNat x by omega,
            Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h.2]
        rw [heq, natToBits_bitsToNat_local]
      · rw [dif_neg h, dif_neg h] }

private lemma addModPerm_natToBits {N : ℕ} (i l : Fin N) :
    addModPerm N i.val (natToBits (Nat.clog 2 N) l.val) =
      natToBits (Nat.clog 2 N) ((i.val + l.val) % N) := by
  have hN_pow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hl_bits : bitsToNat (natToBits (Nat.clog 2 N) l.val) = l.val :=
    bitsToNat_natToBits (lt_of_lt_of_le l.isLt hN_pow)
  simp only [addModPerm, Equiv.coe_fn_mk, hl_bits]
  rw [dif_pos ⟨i.isLt, l.isLt⟩]

private def addModOnFalsePerm (N : ℕ) :
    Equiv.Perm ((Bool × Qubits (Nat.clog 2 N)) × (Bool × Qubits (Nat.clog 2 N))) where
  toFun q := (q.1, if !q.1.1 && !q.2.1 then (q.2.1, addModPerm N (bitsToNat q.1.2) q.2.2) else q.2)
  invFun q :=
    (q.1, if !q.1.1 && !q.2.1 then (q.2.1, (addModPerm N (bitsToNat q.1.2)).symm q.2.2) else q.2)
  left_inv q := by
    rcases q with ⟨⟨rh, rl⟩, ⟨ch, cl⟩⟩
    cases rh <;> cases ch <;> simp
  right_inv q := by
    rcases q with ⟨⟨rh, rl⟩, ⟨ch, cl⟩⟩
    cases rh <;> cases ch <;> simp

private def σ_pre0 (N d : ℕ) :
    Equiv.Perm ((Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N)) :=
  (split2N (Nat.clog 2 N)).trans
    (((Equiv.prodCongr (Equiv.refl (Bool × Qubits (Nat.clog 2 N))) (swapPre N d)).trans
      (addModOnFalsePerm N)).trans (split2N (Nat.clog 2 N)).symm)

private def boolNotPerm : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def swapZeroOnFalsePerm (n : ℕ) :
    Equiv.Perm ((Bool × Qubits n) × (Bool × Qubits n)) where
  toFun q := (q.1, if !q.2.1 then (q.2.1, Equiv.swap (natToBits n 0) q.1.2 q.2.2) else q.2)
  invFun q := (q.1, if !q.2.1 then (q.2.1, Equiv.swap (natToBits n 0) q.1.2 q.2.2) else q.2)
  left_inv q := by
    rcases q with ⟨⟨rh, rl⟩, ⟨ch, cl⟩⟩
    cases ch <;> simp
  right_inv q := by
    rcases q with ⟨⟨rh, rl⟩, ⟨ch, cl⟩⟩
    cases ch <;> simp

private def σ_post0 (N : ℕ) :
    Equiv.Perm ((Bool × Bool) × Qubits (Nat.clog 2 N + Nat.clog 2 N)) :=
  (split2N (Nat.clog 2 N)).trans
    (((Equiv.prodCongr (Equiv.refl (Bool × Qubits (Nat.clog 2 N)))
        (Equiv.prodCongr boolNotPerm (Equiv.refl (Qubits (Nat.clog 2 N))))).trans
      (swapZeroOnFalsePerm (Nat.clog 2 N))).trans (split2N (Nat.clog 2 N)).symm)

private def simO0 {N d : ℕ} (hN : 0 < N)
    (O0 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ) :
    Matrix (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)))
      (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N))) ℂ :=
  (permMat (σ_post0 N) *
    condOp (fun p : Bool × Bool => p.1 && !p.2) O0 *
    permMat (σ_pre0 N d)).submatrix (e0Equiv hN) (e0Equiv hN)

private lemma simO0_isColumnOracle {N d : ℕ} (hN : 0 < N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {H : Matrix (Fin N) (Fin N) ℂ}
    {O0 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ}
    (hO0 : IsColumnOracle H.transpose d O0) :
    IsColumnOracle (KH H).transpose (d + 1) (simO0 hN (d := d) O0) := by
  rcases hO0 with ⟨hU0, νH, hνH_inj, hνH_cov, hνH_act⟩
  refine ⟨?_, ?_⟩
  · refine submatrix_mem_unitary _ ?_
    exact mul_mem (mul_mem (permMat_mem_unitaryGroup _) (condOp_mem_unitary _ hU0))
      (permMat_mem_unitaryGroup _)
  · let n := Nat.clog 2 N
    have hN_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by norm_num) N
    let ν' : Fin (2 * N) → Fin (d + 1) → Fin (2 * N) := fun r l =>
      match e2N N r with
      | (false, i) =>
          if h : l.val < d then (e2N N).symm (true, ⟨(i.val + l.val) % N, Nat.mod_lt _ hN⟩)
          else (e2N N).symm (false, i)
      | (true, i) =>
          if h : l.val < d then (e2N N).symm (true, νH i ⟨l.val, h⟩)
          else (e2N N).symm (false, i)
    refine ⟨ν', ?_, ?_, ?_⟩
    · intro r l₁ l₂ hl
      rcases hr : e2N N r with ⟨a, i⟩
      cases a
      · by_cases h1 : l₁.val < d <;> by_cases h2 : l₂.val < d
        · simp only [ν', hr, dif_pos h1, dif_pos h2] at hl
          have hmod := congrArg (fun x => (Prod.snd ((e2N N) x)).val) hl
          simp only [Equiv.apply_symm_apply] at hmod
          have hl1_lt : l₁.val < N := lt_of_lt_of_le h1 hdN
          have hl2_lt : l₂.val < N := lt_of_lt_of_le h2 hdN
          have heq : l₁.val = l₂.val := by
            have hz : (i.val + l₁.val) % N = (i.val + l₂.val) % N := hmod
            have hsub : ((i.val + l₁.val) % N + (N - i.val)) % N =
                ((i.val + l₂.val) % N + (N - i.val)) % N := congrArg (fun u => (u + (N - i.val)) % N) hz
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + l₁.val + (N - i.val) = N + l₁.val by omega,
              Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hl1_lt] at hsub
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + l₂.val + (N - i.val) = N + l₂.val by omega,
              Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hl2_lt] at hsub
            exact hsub
          exact Fin.ext heq
        · simp only [ν', hr, dif_pos h1, dif_neg h2] at hl
          have hfst := congrArg (fun x => (e2N N x).1) hl
          simp at hfst
        · simp only [ν', hr, dif_neg h1, dif_pos h2] at hl
          have hfst := congrArg (fun x => (e2N N x).1) hl
          simp at hfst
        · exact Fin.ext (by omega)
      · by_cases h1 : l₁.val < d <;> by_cases h2 : l₂.val < d
        · simp only [ν', hr, dif_pos h1, dif_pos h2] at hl
          have hinj := hνH_inj i (congrArg Prod.snd ((e2N N).symm.injective hl))
          exact Fin.ext (by simpa using congrArg Fin.val hinj)
        · simp only [ν', hr, dif_pos h1, dif_neg h2] at hl
          have hfst := congrArg (fun x => (e2N N x).1) hl
          simp at hfst
        · simp only [ν', hr, dif_neg h1, dif_pos h2] at hl
          have hfst := congrArg (fun x => (e2N N x).1) hl
          simp at hfst
        · exact Fin.ext (by omega)
    · intro r c hrc
      simp only [Matrix.transpose_apply, KH, Matrix.submatrix_apply] at hrc
      rcases hr : e2N N r with ⟨a, i⟩
      rcases hc : e2N N c with ⟨b, j⟩
      rw [hr, hc] at hrc
      cases a <;> cases b
      · simp [KHBlock] at hrc
      · simp only [KHBlock, Matrix.of_apply] at hrc
        by_cases hij : i = j
        · subst hij
          refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [ν', hr, dif_pos (by omega : 0 < d), add_zero, Nat.mod_eq_of_lt i.isLt]
          rw [← hc, Equiv.symm_apply_apply]
        · simp [hij] at hrc
      · simp only [KHBlock, Matrix.of_apply] at hrc
        by_cases hij : i = j
        · subst hij
          refine ⟨⟨d, by omega⟩, ?_⟩
          simp only [ν', hr, dif_neg (by omega : ¬ d < d)]
          rw [← hc, Equiv.symm_apply_apply]
        · simp [hij] at hrc
      · simp only [KHBlock, Matrix.of_apply, ne_eq, mul_eq_zero, neg_eq_zero, inv_eq_zero,
          OfNat.ofNat_ne_zero, false_or] at hrc
        obtain ⟨l', hl'⟩ := hνH_cov i j (by simpa using hrc)
        refine ⟨⟨l'.val, by omega⟩, ?_⟩
        simp only [ν', hr, dif_pos l'.isLt, hl']
        rw [← hc, Equiv.symm_apply_apply]
    · intro r l
      unfold ket2
      refine act_submatrix_ket (e0Equiv hN) _ _ _ ?_
      have hl_lt2N : l.val < 2 * N := by omega
      rw [e0Equiv_append_natToBits hN r ⟨l.val, hl_lt2N⟩,
        e0Equiv_append_natToBits hN r (ν' r l)]
      rw [act_mul, act_mul, permMat_act_ket]
      rcases hr : e2N N r with ⟨a, i⟩
      have hi_bits : bitsToNat (natToBits n i.val) = i.val :=
        bitsToNat_natToBits (lt_of_lt_of_le i.isLt hN_pow)
      have hsplit_in : ∀ (b1 b2 : Bool) (u1 u2 : Qubits n),
          (split2N n).symm ((b1, u1), (b2, u2)) = ((b1, b2), Fin.append u1 u2) := fun _ _ _ _ => rfl
      by_cases hld : l.val < d
      · have hl_ltN : l.val < N := lt_of_lt_of_le hld hdN
        have hle2N : e2N N ⟨l.val, hl_lt2N⟩ = (false, ⟨l.val, hl_ltN⟩) := by
          dsimp [e2N]; rw [dif_pos hl_ltN]
        have hswap : swapPre N d (false, natToBits n l.val) = (false, natToBits n l.val) := by
          dsimp [swapPre]
          split_ifs with hdlt
          · refine Equiv.swap_apply_of_ne_of_ne ?_ (by simp)
            intro heq
            have hb := congrArg (fun p : Bool × Qubits n => bitsToNat p.2) heq
            rw [bitsToNat_natToBits (lt_of_lt_of_le hl_ltN hN_pow),
              bitsToNat_natToBits (lt_of_lt_of_le hdlt hN_pow)] at hb
            omega
          · rfl
        rw [hle2N]
        cases a
        · have hν_val : e2N N (ν' r l) = (true, ⟨(i.val + l.val) % N, Nat.mod_lt _ hN⟩) := by
            simp [ν', hr, hld]
          rw [hν_val]
          have hpre : σ_pre0 N d ((false, false), Fin.append (natToBits n i.val) (natToBits n l.val)) =
              ((false, false), Fin.append (natToBits n i.val) (natToBits n ((i.val + l.val) % N))) := by
            dsimp [σ_pre0, split2N, addModOnFalsePerm]
            have hqa : qubitsAppendEquiv n n (Fin.append (natToBits n i.val) (natToBits n l.val)) =
                (natToBits n i.val, natToBits n l.val) :=
              (qubitsAppendEquiv n n).apply_symm_apply (natToBits n i.val, natToBits n l.val)
            rw [hqa]
            simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq]
            rw [hswap]
            rw [hi_bits]
            dsimp only [n]
            rw [addModPerm_natToBits i ⟨l.val, hl_ltN⟩]
            rfl
          rw [hpre, condOp_act_ket]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, permMat_act_ket]
          have hpost : σ_post0 N ((false, false), Fin.append (natToBits n i.val)
                (natToBits n ((i.val + l.val) % N))) =
              ((false, true), Fin.append (natToBits n i.val) (natToBits n ((i.val + l.val) % N))) := by
            dsimp [σ_post0, split2N, boolNotPerm, swapZeroOnFalsePerm]
            have hqa : qubitsAppendEquiv n n (Fin.append (natToBits n i.val)
                  (natToBits n ((i.val + l.val) % N))) =
                (natToBits n i.val, natToBits n ((i.val + l.val) % N)) :=
              (qubitsAppendEquiv n n).apply_symm_apply
                (natToBits n i.val, natToBits n ((i.val + l.val) % N))
            rw [hqa]
            rfl
          rw [hpost]
        · have hν_val : e2N N (ν' r l) = (true, νH i ⟨l.val, hld⟩) := by
            simp [ν', hr, hld]
          rw [hν_val]
          have hpre : σ_pre0 N d ((true, false), Fin.append (natToBits n i.val) (natToBits n l.val)) =
              ((true, false), Fin.append (natToBits n i.val) (natToBits n l.val)) := by
            dsimp [σ_pre0, split2N, addModOnFalsePerm]
            have hqa : qubitsAppendEquiv n n (Fin.append (natToBits n i.val) (natToBits n l.val)) =
                (natToBits n i.val, natToBits n l.val) :=
              (qubitsAppendEquiv n n).apply_symm_apply (natToBits n i.val, natToBits n l.val)
            rw [hqa]
            simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq]
            rw [hswap]
            rfl
          rw [hpre, condOp_act_ket]
          simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [ket_pair_eq (true, false) _ _ (by simpa [ket2, n] using hνH_act i ⟨l.val, hld⟩),
            permMat_act_ket]
          have hpost : σ_post0 N ((true, false), Fin.append (natToBits n i.val)
                (natToBits n (νH i ⟨l.val, hld⟩).val)) =
              ((true, true), Fin.append (natToBits n i.val)
                (natToBits n (νH i ⟨l.val, hld⟩).val)) := by
            dsimp [σ_post0, split2N, boolNotPerm, swapZeroOnFalsePerm]
            have hqa : qubitsAppendEquiv n n (Fin.append (natToBits n i.val)
                  (natToBits n (νH i ⟨l.val, hld⟩).val)) =
                (natToBits n i.val, natToBits n (νH i ⟨l.val, hld⟩).val) :=
              (qubitsAppendEquiv n n).apply_symm_apply
                (natToBits n i.val, natToBits n (νH i ⟨l.val, hld⟩).val)
            rw [hqa]
            rfl
          rw [hpost]
      · have hld_eq : l.val = d := by omega
        have hswap_d : swapPre N d ((e2N N ⟨l.val, hl_lt2N⟩).1,
              natToBits n (e2N N ⟨l.val, hl_lt2N⟩).2.val) = (true, natToBits n 0) := by
          by_cases hdN' : d < N
          · have hle2N : e2N N ⟨l.val, hl_lt2N⟩ = (false, ⟨d, hdN'⟩) := by
              dsimp [e2N]; rw [dif_pos (by omega)]; exact Prod.ext rfl (Fin.ext (by simp [hld_eq]))
            rw [hle2N]
            dsimp [swapPre]
            rw [if_pos hdN', Equiv.swap_apply_left]
          · have hd_eqN : d = N := by omega
            have hle2N : e2N N ⟨l.val, hl_lt2N⟩ = (true, ⟨0, hN⟩) := by
              dsimp [e2N]; rw [dif_neg (by omega)]; exact Prod.ext rfl (Fin.ext (by simp [hld_eq, hd_eqN]))
            rw [hle2N]
            dsimp [swapPre]
            rw [if_neg hdN']
            rfl
        have hν_val : e2N N (ν' r l) = (false, i) := by
          cases a <;> simp [ν', hr, hld]
        rw [hν_val]
        have hpre : σ_pre0 N d ((a, (e2N N ⟨l.val, hl_lt2N⟩).1),
              Fin.append (natToBits n i.val) (natToBits n (e2N N ⟨l.val, hl_lt2N⟩).2.val)) =
            ((a, true), Fin.append (natToBits n i.val) (natToBits n 0)) := by
          dsimp [σ_pre0, split2N, addModOnFalsePerm]
          have hqa : qubitsAppendEquiv n n (Fin.append (natToBits n i.val)
                (natToBits n (e2N N ⟨l.val, hl_lt2N⟩).2.val)) =
              (natToBits n i.val, natToBits n (e2N N ⟨l.val, hl_lt2N⟩).2.val) :=
            (qubitsAppendEquiv n n).apply_symm_apply
              (natToBits n i.val, natToBits n (e2N N ⟨l.val, hl_lt2N⟩).2.val)
          rw [hqa]
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq]
          rw [hswap_d]
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hpre, condOp_act_ket]
        rw [if_neg (by simp), permMat_act_ket]
        have hpost : σ_post0 N ((a, true), Fin.append (natToBits n i.val) (natToBits n 0)) =
            ((a, false), Fin.append (natToBits n i.val) (natToBits n i.val)) := by
          dsimp [σ_post0, split2N, boolNotPerm, swapZeroOnFalsePerm]
          have hqa : qubitsAppendEquiv n n (Fin.append (natToBits n i.val) (natToBits n 0)) =
              (natToBits n i.val, natToBits n 0) :=
            (qubitsAppendEquiv n n).apply_symm_apply (natToBits n i.val, natToBits n 0)
          rw [hqa]
          simp [n]
          rfl
        rw [hpost]

/-! ### Entry Oracle `simO1` for `K_H` -/

private def flipT01 (n b : ℕ) :
    Equiv.Perm ((Bool × Bool × Bool × Bool) × Qubits (n + n + b)) where
  toFun p :=
    let rc := (qubitsAppendEquiv (n + n) b p.2).1
    let r_lo := (qubitsAppendEquiv n n rc).1
    let c_lo := (qubitsAppendEquiv n n rc).2
    let rh := p.1.1
    let ch := p.1.2.1
    let t0 := p.1.2.2.1
    let t1 := p.1.2.2.2
    if rh && ch then ((rh, ch, !t0, t1), p.2)
    else if (rh != ch) && decide (r_lo = c_lo) then ((rh, ch, t0, !t1), p.2)
    else p
  invFun p :=
    let rc := (qubitsAppendEquiv (n + n) b p.2).1
    let r_lo := (qubitsAppendEquiv n n rc).1
    let c_lo := (qubitsAppendEquiv n n rc).2
    let rh := p.1.1
    let ch := p.1.2.1
    let t0 := p.1.2.2.1
    let t1 := p.1.2.2.2
    if rh && ch then ((rh, ch, !t0, t1), p.2)
    else if (rh != ch) && decide (r_lo = c_lo) then ((rh, ch, t0, !t1), p.2)
    else p
  left_inv p := by
    rcases p with ⟨⟨rh, ch, t0, t1⟩, rcz⟩
    cases rh <;> cases ch <;>
      by_cases h : (qubitsAppendEquiv n n (qubitsAppendEquiv (n + n) b rcz).1).1 =
          (qubitsAppendEquiv n n (qubitsAppendEquiv (n + n) b rcz).1).2 <;>
      simp [h]
  right_inv p := by
    rcases p with ⟨⟨rh, ch, t0, t1⟩, rcz⟩
    cases rh <;> cases ch <;>
      by_cases h : (qubitsAppendEquiv n n (qubitsAppendEquiv (n + n) b rcz).1).1 =
          (qubitsAppendEquiv n n (qubitsAppendEquiv (n + n) b rcz).1).2 <;>
      simp [h]

private def simO1 {N b : ℕ} (hN : 0 < N)
    (O1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ) :
    Matrix (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 2)))
      (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 2))) ℂ :=
  (permMat (flipT01 (Nat.clog 2 N) b) *
    condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) O1).submatrix
      (e1Equiv2 hN b) (e1Equiv2 hN b)

private lemma simO0_eq_reg {N d b w : ℕ} (hN : 0 < N)
    (O0 : Matrix (OptimalQLSP.OracleRegisters N b w 0)
      (OptimalQLSP.OracleRegisters N b w 0) ℂ) :
    simO0 hN (d := d) O0 =
      ((permMat (σ_post0 N) :
          Matrix ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0)
            ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) ℂ) *
        condOp (fun p : Bool × Bool => p.1 && !p.2) O0 *
        (permMat (σ_pre0 N d) :
          Matrix ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0)
            ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) ℂ)).submatrix
        (e0Equiv hN : Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) ≃
          (Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0)
        (e0Equiv hN : Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) ≃
          (Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := rfl

private lemma simO1_eq_reg {N b w : ℕ} (hN : 0 < N)
    (O1 : Matrix (OptimalQLSP.OracleRegisters N b w 1)
      (OptimalQLSP.OracleRegisters N b w 1) ℂ) :
    simO1 hN O1 =
      ((permMat (flipT01 (Nat.clog 2 N) b) :
          Matrix ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1)
            ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) ℂ) *
        condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) O1 *
        (permMat (Equiv.refl ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1)) :
          Matrix ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1)
            ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) ℂ)).submatrix
        (e1Equiv2 hN b : Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 2)) ≃
          (Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1)
        (e1Equiv2 hN b : Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 2)) ≃
          (Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) := by
  simp only [simO1, permMat_refl, Matrix.mul_one]
  rfl

private def decode2 {b : ℕ} (decode : Qubits b → ℂ) : Qubits (b + 2) → ℂ :=
  fun z => if z 0 then -(decode (Fin.tail (Fin.tail z))) / 2
    else if (Fin.tail z) 0 then (2⁻¹ : ℂ) else 0

private lemma simO1_isEntryOracle {N b : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℂ) (decode : Qubits b → ℂ)
    {O1 : Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
      (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ}
    (hO1 : IsEntryOracle H decode O1) :
    IsEntryOracle (KH H) (decode2 decode) (simO1 hN O1) := by
  rcases hO1 with ⟨hU1, code1, hdec1, hact1⟩
  let n := Nat.clog 2 N
  have hN_pow : N ≤ 2 ^ n := Nat.le_pow_clog (by norm_num) N
  refine ⟨?_, ?_⟩
  · refine submatrix_mem_unitary _ ?_
    exact mul_mem (permMat_mem_unitaryGroup _) (condOp_mem_unitary _ hU1)
  · let code' : Fin (2 * N) → Fin (2 * N) → Qubits (b + 2) := fun r c =>
      match e2N N r, e2N N c with
      | (false, i), (true, j) => Fin.cons false (Fin.cons (decide (i = j)) 0)
      | (true, i), (false, j) => Fin.cons false (Fin.cons (decide (i = j)) 0)
      | (true, i), (true, j) => Fin.cons true (Fin.cons false (code1 i j))
      | (false, _), (false, _) => 0
    refine ⟨code', ?_, ?_⟩
    · intro r c
      simp only [KH, Matrix.submatrix_apply, KHBlock, Matrix.of_apply]
      rcases hr : e2N N r with ⟨a, i⟩
      rcases hc : e2N N c with ⟨b', j⟩
      cases a <;> cases b'
      · simp [code', hr, hc, decode2]; rfl
      · by_cases hij : i = j <;> simp [code', hr, hc, decode2, hij]
      · by_cases hij : i = j <;> simp [code', hr, hc, decode2, hij]
      · simp only [code', hr, hc, decode2, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, hdec1 i j]
        ring
    · intro r c z'
      let t0 := z' 0
      let t1 := (Fin.tail z') 0
      let z := Fin.tail (Fin.tail z')
      have hz_eq : z' = Fin.cons t0 (Fin.cons t1 z) := by
        dsimp [t0, t1, z]
        rw [Fin.cons_self_tail (Fin.tail z'), Fin.cons_self_tail z']
      rw [hz_eq]
      refine act_submatrix_ket (e1Equiv2 hN b) _ _ _ ?_
      rw [e1Equiv2_append hN b r c t0 t1 z, act_mul]
      rcases hr : e2N N r with ⟨a, i⟩
      rcases hc : e2N N c with ⟨b', j⟩
      have hrc_eq : (natToBits n i.val = natToBits n j.val) ↔ i = j := by
        constructor
        · intro heq
          have hb := congrArg bitsToNat heq
          rw [bitsToNat_natToBits (lt_of_lt_of_le i.isLt hN_pow),
            bitsToNat_natToBits (lt_of_lt_of_le j.isLt hN_pow)] at hb
          exact Fin.ext hb
        · intro hij; subst hij; rfl
      have hrc_split :
          (qubitsAppendEquiv n n (qubitsAppendEquiv (n + n) b
            (Fin.append (Fin.append (natToBits n i.val) (natToBits n j.val)) z)).1) =
            (natToBits n i.val, natToBits n j.val) := by
        have h1 : (qubitsAppendEquiv (n + n) b
            (Fin.append (Fin.append (natToBits n i.val) (natToBits n j.val)) z)).1 =
            Fin.append (natToBits n i.val) (natToBits n j.val) := by
          have := (qubitsAppendEquiv (n + n) b).apply_symm_apply
            (Fin.append (natToBits n i.val) (natToBits n j.val), z)
          exact congrArg Prod.fst this
        rw [h1]
        exact (qubitsAppendEquiv n n).apply_symm_apply (natToBits n i.val, natToBits n j.val)
      cases a <;> cases b'
      · have hcode : code' r c = 0 := by simp [code', hr, hc]
        rw [hcode, add_zero, e1Equiv2_append hN b r c t0 t1 z, hr, hc, condOp_act_ket]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, permMat_act_ket]
        simp [flipT01]
      · have hcode : code' r c = Fin.cons false (Fin.cons (decide (i = j)) 0) := by
          simp [code', hr, hc]
        rw [hcode, fin_cons_add_fin_cons, fin_cons_add_fin_cons, add_zero,
          e1Equiv2_append hN b r c (xor t0 false) (xor t1 (decide (i = j))) z, hr, hc,
          condOp_act_ket]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, permMat_act_ket]
        dsimp [flipT01]
        rw [hrc_split]
        by_cases hij : i = j
        · simp [hij]
        · have hne : natToBits n i.val ≠ natToBits n j.val := fun h => hij (hrc_eq.mp h)
          simp [hij, hne]
      · have hcode : code' r c = Fin.cons false (Fin.cons (decide (i = j)) 0) := by
          simp [code', hr, hc]
        rw [hcode, fin_cons_add_fin_cons, fin_cons_add_fin_cons, add_zero,
          e1Equiv2_append hN b r c (xor t0 false) (xor t1 (decide (i = j))) z, hr, hc,
          condOp_act_ket]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, permMat_act_ket]
        dsimp [flipT01]
        rw [hrc_split]
        by_cases hij : i = j
        · simp [hij]
        · have hne : natToBits n i.val ≠ natToBits n j.val := fun h => hij (hrc_eq.mp h)
          simp [hij, hne]
      · have hcode : code' r c = Fin.cons true (Fin.cons false (code1 i j)) := by
          simp [code', hr, hc]
        rw [hcode, fin_cons_add_fin_cons, fin_cons_add_fin_cons,
          e1Equiv2_append hN b r c (xor t0 true) (xor t1 false) (z + code1 i j), hr, hc,
          condOp_act_ket]
        simp only [Bool.and_self, ↓reduceIte]
        rw [ket_pair_eq (true, true, t0, t1) _ _ (hact1 i j z), permMat_act_ket]
        simp [flipT01]

private def simO {N d b w : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ) :
    (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k)
      (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k) ℂ
  | 0 => simO0 hN (d := d) (O 0)
  | 1 => simO1 hN (O 1)
  | 2 => simO0 hN (d := d) (O 0)
  | 3 => simO1 hN (O 1)
  | 4 => 1

private lemma simO_isTwoSidedSparseAccess {N d b w : ℕ} (hN : 0 < N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (decode : Qubits b → ℂ)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (haccess : LinearSystemAccess.IsTwoSidedSparseAccess H d decode (O 0) (O 2) (O 1) (O 3)) :
    LinearSystemAccess.IsTwoSidedSparseAccess (KH H) (d + 1) (decode2 decode)
      (simO (d := d) hN O 0) (simO (d := d) hN O 2)
      (simO (d := d) hN O 1) (simO (d := d) hN O 3) := by
  have hcol : IsColumnOracle (KH H).transpose (d + 1) (simO0 hN (d := d) (O 0)) :=
    simO0_isColumnOracle hN hd1 hdN haccess.2.2.2.1
  have hent : IsEntryOracle (KH H) (decode2 decode) (simO1 hN (O 1)) :=
    simO1_isEntryOracle hN H decode haccess.2.2.2.2.1
  have hKH_herm : (KH H).IsHermitian := KH_isHermitian hH
  have hKH_ct : (KH H).conjTranspose = KH H := hKH_herm.eq
  refine ⟨by omega, by omega, by omega, hcol, hent, ?_, ?_⟩
  · simpa [simO, hKH_ct] using hcol
  · simpa [simO, hKH_ct] using hent

/-! ## Section 4: Compiling `c_14` over `O` with 1 Query per Simulated Call -/

private def boolPairEquiv : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

private def boolTripleEquiv : Bool × (Bool × Bool) ≃ Fin 8 :=
  (Equiv.prodCongr finTwoEquiv.symm boolPairEquiv).trans finProdFinEquiv

private def boolQuadEquiv : Bool × Bool × Bool × Bool ≃ Fin 16 :=
  (Equiv.prodCongr finTwoEquiv.symm
    ((Equiv.prodCongr finTwoEquiv.symm boolPairEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

private def boolFiveEquiv : Bool × (Bool × Bool × Bool × Bool) ≃ Fin 32 :=
  (Equiv.prodCongr finTwoEquiv.symm boolQuadEquiv).trans finProdFinEquiv

private def togEquiv {I_H J : Type*} {w_H : ℕ} {α : Type*}
    (e_step : I_H ≃ α × (J × Fin w_H)) (cond : α → Bool) :
    Equiv.Perm (Bool × I_H) where
  toFun p := (xor p.1 (cond (e_step p.2).1), p.2)
  invFun p := (xor p.1 (cond (e_step p.2).1), p.2)
  left_inv p := by rcases p with ⟨b, x⟩; cases b <;> cases h : cond (e_step x).1 <;> simp [h]
  right_inv p := by rcases p with ⟨b, x⟩; cases b <;> cases h : cond (e_step x).1 <;> simp [h]

private def cqueryLayout {N b w : ℕ} {I_H : Type*} {w_H m : ℕ} {α : Type}
    [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) :
    Bool × I_H ≃ Bool × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin (m * w_H)) where
  toFun p := (p.1, (e_step p.2).2.1, finProdFinEquiv (eα (e_step p.2).1, (e_step p.2).2.2))
  invFun q :=
    let p := finProdFinEquiv.symm q.2.2
    (q.1, e_step.symm (eα.symm p.1, q.2.1, p.2))
  left_inv p := by rcases p with ⟨b, s⟩; simp
  right_inv q := by rcases q with ⟨b, r, mw⟩; dsimp; simp; exact finProdFinEquiv.apply_symm_apply mw

private def cqueryOnCond {N b w : ℕ} {I_H : Type} [Fintype I_H] [DecidableEq I_H]
    {w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Bool × I_H) :=
  let tog := togEquiv e_step cond
  [.known ⟨permMat tog, permMat_mem_unitaryGroup tog⟩,
   .controlledQuery k_tgt rfl adj (m * w_H) (cqueryLayout k_tgt e_step eα),
   .known ⟨permMat tog, permMat_mem_unitaryGroup tog⟩]

private def simOneQuery {N b w : ℕ} {I_H : Type} [Fintype I_H] [DecidableEq I_H]
    {w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) (σ₁ σ₂ : Equiv.Perm I_H) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Bool × I_H) :=
  let P₁ : Equiv.Perm (Bool × I_H) := Equiv.prodCongr (Equiv.refl Bool) σ₁
  let P₂ : Equiv.Perm (Bool × I_H) := Equiv.prodCongr (Equiv.refl Bool) σ₂
  [.known ⟨permMat P₁, permMat_mem_unitaryGroup P₁⟩] ++
    cqueryOnCond k_tgt adj e_step eα cond ++
    [.known ⟨permMat P₂, permMat_mem_unitaryGroup P₂⟩]

private lemma circuit_unitary_nil {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary ([] : FiniteOracleCircuit J ctl I) O = 1 := rfl

private lemma circuit_unitary_single {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary ([s] : FiniteOracleCircuit J ctl I) O = s.mat O := by
  simp [FiniteOracleCircuit.unitary]

private lemma circuit_unitary_cons {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J ctl I) (c : FiniteOracleCircuit J ctl I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary (s :: c) O = c.unitary O * s.mat O := by
  simp [FiniteOracleCircuit.unitary]

private lemma circuit_unitary_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (c₁ ++ c₂).unitary O = c₂.unitary O * c₁.unitary O := by
  simp [FiniteOracleCircuit.unitary]

private lemma circuit_mulVec_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (v : I → ℂ) :
    (c₁ ++ c₂).unitary O *ᵥ v = c₂.unitary O *ᵥ (c₁.unitary O *ᵥ v) := by
  rw [circuit_unitary_append, Matrix.mulVec_mulVec]

private lemma circuit_mulVec_three {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s₁ s₂ s₃ : FiniteOracleStep J ctl I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (v : I → ℂ) :
    FiniteOracleCircuit.unitary ([s₁, s₂, s₃] : FiniteOracleCircuit J ctl I) O *ᵥ v =
      s₃.mat O *ᵥ (s₂.mat O *ᵥ (s₁.mat O *ᵥ v)) := by
  simp only [FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
    Matrix.mulVec_mulVec]

private lemma circuit_queryCount_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (k : Fin r) :
    (c₁ ++ c₂).queryCount k = c₁.queryCount k + c₂.queryCount k := by
  simp [FiniteOracleCircuit.queryCount, List.countP_append]

private lemma controlledQuery_mulVec_eb_false {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (k : Fin r) (hk : ctl k = true) (adj : Bool) (w : ℕ) (layout : I ≃ Bool × (J k × Fin w))
    {x : I} (hx : (layout x).1 = false) :
    (FiniteOracleStep.controlledQuery k hk adj w layout).mat O *ᵥ eb x = eb x := by
  ext y
  rw [mulVec_eb, eb_apply]
  dsimp only [FiniteOracleStep.mat]
  rw [Matrix.submatrix_apply, controlled, Matrix.of_apply, hx]
  by_cases hy : (layout y).1 = false
  · simp only [hy, ↓reduceIte, Bool.false_eq_true, Matrix.one_apply]
    by_cases heq : y = x
    · subst heq; simp
    · have hne : (layout y).2 ≠ (layout x).2 := by
        intro h2; apply heq; apply layout.injective; exact Prod.ext (hy.trans hx.symm) h2
      simp [heq, hne]
  · have hne2 : y ≠ x := fun h => hy (by rw [h, hx])
    simp [hy, hne2]

private lemma controlledQuery_mulVec_eb_true {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (k : Fin r) (hk : ctl k = true) (adj : Bool) (w : ℕ) (layout : I ≃ Bool × (J k × Fin w))
    {x : I} (hx : (layout x).1 = true) :
    (FiniteOracleStep.controlledQuery k hk adj w layout).mat O *ᵥ eb x =
      ∑ j' : J k, (if adj then star (O k) else O k) j' (layout x).2.1 •
        eb (layout.symm (true, (j', (layout x).2.2))) := by
  ext y
  rw [mulVec_eb, Finset.sum_apply]
  dsimp only [FiniteOracleStep.mat]
  rw [Matrix.submatrix_apply, controlled, Matrix.of_apply, hx]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  by_cases hy1 : (layout y).1 = true
  · simp only [hy1, ↓reduceIte, kronecker_apply', Matrix.one_apply]
    by_cases hw : (layout y).2.2 = (layout x).2.2
    · rw [if_pos hw, mul_one, Finset.sum_eq_single (layout y).2.1]
      · have hy : y = layout.symm (true, ((layout y).2.1, (layout x).2.2)) := by
          apply layout.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hy1 (Prod.ext rfl hw)
        rw [← hy]; simp
      · intro j' _ hj'
        have hne : y ≠ layout.symm (true, (j', (layout x).2.2)) := by
          intro h; apply hj'
          have := congrArg (fun z => (layout z).2.1) h
          simpa using this.symm
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [if_neg hw, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : y ≠ layout.symm (true, (j', (layout x).2.2)) := by
        intro h; apply hw
        have := congrArg (fun z => (layout z).2.2) h
        simpa using this
      simp [hne]
  · rw [if_neg hy1]
    symm
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hne : y ≠ layout.symm (true, (j', (layout x).2.2)) := by
      intro h; apply hy1
      have := congrArg (fun z => (layout z).1) h
      simpa using this
    simp [hne]

private lemma cqueryOnCond_mulVec_false {N b w : ℕ} {I_H : Type} [Fintype I_H] [DecidableEq I_H]
    {w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) (x : I_H) :
    (cqueryOnCond k_tgt adj e_step eα cond).unitary O *ᵥ eb (false, x) =
      ∑ y : I_H,
        ((condOp cond (Matrix.kronecker (if adj then star (O k_tgt) else O k_tgt)
          (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_step e_step) y x • eb (false, y) := by
  set tog := togEquiv e_step cond
  set lay := cqueryLayout k_tgt e_step eα
  set U := if adj then star (O k_tgt) else O k_tgt
  have htog_mat : (FiniteOracleStep.known (allowControl := fun _ => true)
      ⟨permMat tog, permMat_mem_unitaryGroup tog⟩).mat O = permMat tog := rfl
  simp only [cqueryOnCond]
  rw [circuit_mulVec_three, htog_mat, permMat_mulVec_eb]
  by_cases hcx : cond (e_step x).1 = true
  · have htog1 : tog (false, x) = (true, x) := by simp [tog, togEquiv, hcx]
    rw [htog1]
    have hlay1 : (lay (true, x)).1 = true := rfl
    rw [controlledQuery_mulVec_eb_true O k_tgt rfl adj (m * w_H) lay hlay1, Matrix.mulVec_sum]
    have hsum1 :
        (∑ j' : OptimalQLSP.OracleRegisters N b w k_tgt,
          permMat tog *ᵥ (U j' (lay (true, x)).2.1 •
            eb (lay.symm (true, (j', (lay (true, x)).2.2))))) =
          ∑ j' : OptimalQLSP.OracleRegisters N b w k_tgt,
            U j' (e_step x).2.1 • eb (false, e_step.symm ((e_step x).1, (j', (e_step x).2.2))) := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.mulVec_smul, permMat_mulVec_eb]
      have hsymm : lay.symm (true, (j', (lay (true, x)).2.2)) =
          (true, e_step.symm ((e_step x).1, (j', (e_step x).2.2))) := by
        dsimp [lay, cqueryLayout]
        simp
      rw [hsymm]
      have htog2 : tog (true, e_step.symm ((e_step x).1, (j', (e_step x).2.2))) =
          (false, e_step.symm ((e_step x).1, (j', (e_step x).2.2))) := by
        simp [tog, togEquiv, hcx]
      rw [htog2]
      rfl
    rw [hsum1]
    symm
    rw [Fintype.sum_equiv e_step
        (fun y => ((condOp cond (Matrix.kronecker U (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix
          e_step e_step) y x • eb (false, y))
        (fun z => (condOp cond (Matrix.kronecker U (1 : Matrix (Fin w_H) (Fin w_H) ℂ)))
          z (e_step x) • eb (false, e_step.symm z))
        (fun y => by simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply])]
    simp only [condOp, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (e_step x).1]
    · rw [Fintype.sum_prod_type]
      simp [hcx, Matrix.one_apply]
    · intro a _ ha
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [ha]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  · have hcf : cond (e_step x).1 = false := Bool.eq_false_iff.mpr hcx
    have htog1 : tog (false, x) = (false, x) := by simp [tog, togEquiv, hcf]
    rw [htog1, controlledQuery_mulVec_eb_false O k_tgt rfl adj (m * w_H) lay (by rfl),
      permMat_mulVec_eb, htog1]
    symm
    rw [Fintype.sum_equiv e_step
        (fun y => ((condOp cond (Matrix.kronecker U (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix
          e_step e_step) y x • eb (false, y))
        (fun z => (condOp cond (Matrix.kronecker U (1 : Matrix (Fin w_H) (Fin w_H) ℂ)))
          z (e_step x) • eb (false, e_step.symm z))
        (fun y => by simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply])]
    simp only [condOp, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (e_step x).1]
    · simp [hcf, Matrix.one_apply]
    · intro a _ ha
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [ha]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma simOneQuery_mulVec_false {N b w : ℕ} {I_H : Type} [Fintype I_H] [DecidableEq I_H]
    {w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) (σ₁ σ₂ : Equiv.Perm I_H) (x : I_H) :
    (simOneQuery k_tgt adj e_step eα cond σ₁ σ₂).unitary O *ᵥ eb (false, x) =
      ∑ y : I_H,
        (permMat σ₂ *
          (condOp cond (Matrix.kronecker (if adj then star (O k_tgt) else O k_tgt)
            (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_step e_step *
          permMat σ₁) y x • eb (false, y) := by
  let P₁ : Equiv.Perm (Bool × I_H) := Equiv.prodCongr (Equiv.refl Bool) σ₁
  let P₂ : Equiv.Perm (Bool × I_H) := Equiv.prodCongr (Equiv.refl Bool) σ₂
  let M := (condOp cond (Matrix.kronecker (if adj then star (O k_tgt) else O k_tgt)
    (1 : Matrix (Fin w_H) (Fin w_H) ℂ))).submatrix e_step e_step
  have hP1 : (FiniteOracleStep.known (allowControl := fun _ => true)
      ⟨permMat P₁, permMat_mem_unitaryGroup P₁⟩).mat O = permMat P₁ := rfl
  have hP2 : (FiniteOracleStep.known (allowControl := fun _ => true)
      ⟨permMat P₂, permMat_mem_unitaryGroup P₂⟩).mat O = permMat P₂ := rfl
  simp only [simOneQuery]
  rw [circuit_mulVec_append, circuit_mulVec_append, circuit_unitary_single, circuit_unitary_single,
    hP1, hP2, permMat_mulVec_eb]
  have hP1_x : P₁ (false, x) = (false, σ₁ x) := rfl
  rw [hP1_x, cqueryOnCond_mulVec_false, Matrix.mulVec_sum]
  have hsum :
      (∑ z : I_H, permMat P₂ *ᵥ (M z (σ₁ x) • eb (false, z))) =
        ∑ z : I_H, M z (σ₁ x) • eb (false, σ₂ z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mulVec_smul, permMat_mulVec_eb]
    rfl
  rw [hsum]
  rw [← Fintype.sum_equiv σ₂ (fun z => M z (σ₁ x) • eb (false, σ₂ z))
      (fun y => (permMat σ₂ * M * permMat σ₁) y x • eb (false, y)) fun z => ?_]
  congr 1
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ₁ x)]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro u _ huz
      have hne : σ₂ z ≠ σ₂ u := fun h => huz (σ₂.injective h).symm
      simp [hne]
    · intro hz; exact False.elim (hz (Finset.mem_univ _))
  · intro v _ hv; simp [hv]
  · intro hx; exact False.elim (hx (Finset.mem_univ _))

private lemma simOneQuery_queryCount {N b w : ℕ} {I_H : Type} [Fintype I_H] [DecidableEq I_H]
    {w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) (σ₁ σ₂ : Equiv.Perm I_H) (j : Fin 5) :
    (simOneQuery k_tgt adj e_step eα cond σ₁ σ₂).queryCount j = if j = k_tgt then 1 else 0 := by
  simp only [simOneQuery, cqueryOnCond, FiniteOracleCircuit.queryCount]
  by_cases hj : j = k_tgt
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private def stepOracleUnitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) : FiniteOracleStep J ctl I → Prop
  | .known _ => True
  | .query k _ _ _ => O k ∈ Matrix.unitaryGroup (J k) ℂ
  | .controlledQuery k _ _ _ _ => O k ∈ Matrix.unitaryGroup (J k) ℂ

private lemma step_mat_mem_unitaryGroup {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (s : FiniteOracleStep J ctl I) (hs : stepOracleUnitary O s) :
    s.mat O ∈ Matrix.unitaryGroup I ℂ := by
  cases s with
  | known U => exact U.2
  | query k adj w layout =>
      have hOk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
        cases adj <;> simp [stepOracleUnitary] at hs <;> simp [hs]
      exact submatrix_mem_unitary layout (kronecker_mem_unitary hOk (one_mem _))
  | controlledQuery k _ adj w layout =>
      have hOk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
        cases adj <;> simp [stepOracleUnitary] at hs <;> simp [hs]
      exact submatrix_mem_unitary layout (controlled_mem_unitary (kronecker_mem_unitary hOk (one_mem _)))

private lemma circuit_unitary_mem_unitaryGroup {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hsteps : ∀ s ∈ c, stepOracleUnitary O s) :
    c.unitary O ∈ Matrix.unitaryGroup I ℂ := by
  unfold FiniteOracleCircuit.unitary
  have hprod : ∀ l : List (Matrix I I ℂ), (∀ M ∈ l, M ∈ Matrix.unitaryGroup I ℂ) →
      l.prod ∈ Matrix.unitaryGroup I ℂ := by
    intro l hl
    induction l with
    | nil => exact one_mem _
    | cons m ms ih =>
        rw [List.prod_cons]
        exact mul_mem (hl m (by simp)) (ih fun x hx => hl x (by simp [hx]))
  refine hprod _ fun M hM => ?_
  rw [List.mem_reverse, List.mem_map] at hM
  rcases hM with ⟨s, hs, rfl⟩
  exact step_mat_mem_unitaryGroup s (hsteps s hs)

private lemma simOneQuery_steps_oracleUnitary {N b w : ℕ} {I_H : Type}
    [Fintype I_H] [DecidableEq I_H] {w_H m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k_tgt : Fin 5) (adj : Bool)
    (e_step : I_H ≃ α × (OptimalQLSP.OracleRegisters N b w k_tgt × Fin w_H))
    (eα : α ≃ Fin m) (cond : α → Bool) (σ₁ σ₂ : Equiv.Perm I_H)
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (hOk : O k_tgt ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w k_tgt) ℂ) :
    ∀ s ∈ simOneQuery k_tgt adj e_step eα cond σ₁ σ₂, stepOracleUnitary O s := by
  intro s hs
  simp only [simOneQuery, cqueryOnCond, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | (rfl | rfl | rfl)) | rfl
  · trivial
  · trivial
  · exact hOk
  · trivial
  · trivial

private def compileQueryStep {N d b w a_14 : ℕ} (hN : 0 < N)
    (k : Fin 5) (adj : Bool) (w_step : ℕ)
    (layout_step : Qubits a_14 × Fin (2 * N) ≃
      OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k × Fin w_step) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Bool × (Qubits a_14 × Fin (2 * N))) :=
  match k, layout_step with
  | ⟨0, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) × Fin w_step :=
        layout_step.trans (Equiv.prodCongr (e0Equiv hN) (Equiv.refl (Fin w_step)))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × Bool) × (OptimalQLSP.OracleRegisters N b w 0 × Fin w_step) :=
        e_reg.trans (Equiv.prodAssoc (Bool × Bool) _ (Fin w_step))
      let σ₁ := e_reg.trans ((Equiv.prodCongr (σ_pre0 N d) (Equiv.refl (Fin w_step))).trans e_reg.symm)
      let σ₂ := e_reg.trans ((Equiv.prodCongr (σ_post0 N) (Equiv.refl (Fin w_step))).trans e_reg.symm)
      if adj then simOneQuery 0 true e_step boolPairEquiv (fun p => p.1 && !p.2) σ₂.symm σ₁.symm
      else simOneQuery 0 false e_step boolPairEquiv (fun p => p.1 && !p.2) σ₁ σ₂
  | ⟨1, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) × Fin w_step :=
        layout_step.trans (Equiv.prodCongr (e1Equiv2 hN b) (Equiv.refl (Fin w_step)))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × Bool × Bool × Bool) × (OptimalQLSP.OracleRegisters N b w 1 × Fin w_step) :=
        e_reg.trans (Equiv.prodAssoc (Bool × Bool × Bool × Bool) _ (Fin w_step))
      let σ₂ := e_reg.trans
        ((Equiv.prodCongr (flipT01 (Nat.clog 2 N) b) (Equiv.refl (Fin w_step))).trans e_reg.symm)
      if adj then simOneQuery 1 true e_step boolQuadEquiv (fun p => p.1 && p.2.1) σ₂.symm (Equiv.refl _)
      else simOneQuery 1 false e_step boolQuadEquiv (fun p => p.1 && p.2.1) (Equiv.refl _) σ₂
  | ⟨2, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) × Fin w_step :=
        layout_step.trans (Equiv.prodCongr (e0Equiv hN) (Equiv.refl (Fin w_step)))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × Bool) × (OptimalQLSP.OracleRegisters N b w 0 × Fin w_step) :=
        e_reg.trans (Equiv.prodAssoc (Bool × Bool) _ (Fin w_step))
      let σ₁ := e_reg.trans ((Equiv.prodCongr (σ_pre0 N d) (Equiv.refl (Fin w_step))).trans e_reg.symm)
      let σ₂ := e_reg.trans ((Equiv.prodCongr (σ_post0 N) (Equiv.refl (Fin w_step))).trans e_reg.symm)
      if adj then simOneQuery 0 true e_step boolPairEquiv (fun p => p.1 && !p.2) σ₂.symm σ₁.symm
      else simOneQuery 0 false e_step boolPairEquiv (fun p => p.1 && !p.2) σ₁ σ₂
  | ⟨3, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) × Fin w_step :=
        layout_step.trans (Equiv.prodCongr (e1Equiv2 hN b) (Equiv.refl (Fin w_step)))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × Bool × Bool × Bool) × (OptimalQLSP.OracleRegisters N b w 1 × Fin w_step) :=
        e_reg.trans (Equiv.prodAssoc (Bool × Bool × Bool × Bool) _ (Fin w_step))
      let σ₂ := e_reg.trans
        ((Equiv.prodCongr (flipT01 (Nat.clog 2 N) b) (Equiv.refl (Fin w_step))).trans e_reg.symm)
      if adj then simOneQuery 1 true e_step boolQuadEquiv (fun p => p.1 && p.2.1) σ₂.symm (Equiv.refl _)
      else simOneQuery 1 false e_step boolQuadEquiv (fun p => p.1 && p.2.1) (Equiv.refl _) σ₂
  | ⟨4, _⟩, _ => []
  | ⟨n + 5, hk⟩, _ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 n) hk)

private def compileControlledQueryStep {N d b w a_14 : ℕ} (hN : 0 < N)
    (k : Fin 5) (adj : Bool) (w_step : ℕ)
    (layout_step : Qubits a_14 × Fin (2 * N) ≃
      Bool × (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k × Fin w_step)) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Bool × (Qubits a_14 × Fin (2 * N))) :=
  match k, layout_step with
  | ⟨0, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          Bool × (((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) × Fin w_step) :=
        layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr (e0Equiv hN) (Equiv.refl (Fin w_step))))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × (Bool × Bool)) × (OptimalQLSP.OracleRegisters N b w 0 × Fin w_step) :=
        e_reg.trans ((Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodAssoc (Bool × Bool) _ (Fin w_step))).trans
            (Equiv.prodAssoc Bool (Bool × Bool) _).symm)
      let σ₁ := e_reg.trans
        ((ctlPerm (Equiv.prodCongr (σ_pre0 N d) (Equiv.refl (Fin w_step)))).trans e_reg.symm)
      let σ₂ := e_reg.trans
        ((ctlPerm (Equiv.prodCongr (σ_post0 N) (Equiv.refl (Fin w_step)))).trans e_reg.symm)
      if adj then simOneQuery 0 true e_step boolTripleEquiv (fun p => p.1 && (p.2.1 && !p.2.2)) σ₂.symm σ₁.symm
      else simOneQuery 0 false e_step boolTripleEquiv (fun p => p.1 && (p.2.1 && !p.2.2)) σ₁ σ₂
  | ⟨1, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          Bool × (((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) × Fin w_step) :=
        layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr (e1Equiv2 hN b) (Equiv.refl (Fin w_step))))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × (Bool × Bool × Bool × Bool)) × (OptimalQLSP.OracleRegisters N b w 1 × Fin w_step) :=
        e_reg.trans ((Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodAssoc (Bool × Bool × Bool × Bool) _ (Fin w_step))).trans
            (Equiv.prodAssoc Bool (Bool × Bool × Bool × Bool) _).symm)
      let σ₂ := e_reg.trans
        ((ctlPerm (Equiv.prodCongr (flipT01 (Nat.clog 2 N) b) (Equiv.refl (Fin w_step)))).trans e_reg.symm)
      if adj then simOneQuery 1 true e_step boolFiveEquiv (fun p => p.1 && (p.2.1 && p.2.2.1)) σ₂.symm (Equiv.refl _)
      else simOneQuery 1 false e_step boolFiveEquiv (fun p => p.1 && (p.2.1 && p.2.2.1)) (Equiv.refl _) σ₂
  | ⟨2, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          Bool × (((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) × Fin w_step) :=
        layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr (e0Equiv hN) (Equiv.refl (Fin w_step))))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × (Bool × Bool)) × (OptimalQLSP.OracleRegisters N b w 0 × Fin w_step) :=
        e_reg.trans ((Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodAssoc (Bool × Bool) _ (Fin w_step))).trans
            (Equiv.prodAssoc Bool (Bool × Bool) _).symm)
      let σ₁ := e_reg.trans
        ((ctlPerm (Equiv.prodCongr (σ_pre0 N d) (Equiv.refl (Fin w_step)))).trans e_reg.symm)
      let σ₂ := e_reg.trans
        ((ctlPerm (Equiv.prodCongr (σ_post0 N) (Equiv.refl (Fin w_step)))).trans e_reg.symm)
      if adj then simOneQuery 0 true e_step boolTripleEquiv (fun p => p.1 && (p.2.1 && !p.2.2)) σ₂.symm σ₁.symm
      else simOneQuery 0 false e_step boolTripleEquiv (fun p => p.1 && (p.2.1 && !p.2.2)) σ₁ σ₂
  | ⟨3, _⟩, layout_step =>
      let e_reg : Qubits a_14 × Fin (2 * N) ≃
          Bool × (((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) × Fin w_step) :=
        layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr (e1Equiv2 hN b) (Equiv.refl (Fin w_step))))
      let e_step : Qubits a_14 × Fin (2 * N) ≃
          (Bool × (Bool × Bool × Bool × Bool)) × (OptimalQLSP.OracleRegisters N b w 1 × Fin w_step) :=
        e_reg.trans ((Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodAssoc (Bool × Bool × Bool × Bool) _ (Fin w_step))).trans
            (Equiv.prodAssoc Bool (Bool × Bool × Bool × Bool) _).symm)
      let σ₂ := e_reg.trans
        ((ctlPerm (Equiv.prodCongr (flipT01 (Nat.clog 2 N) b) (Equiv.refl (Fin w_step)))).trans e_reg.symm)
      if adj then simOneQuery 1 true e_step boolFiveEquiv (fun p => p.1 && (p.2.1 && p.2.2.1)) σ₂.symm (Equiv.refl _)
      else simOneQuery 1 false e_step boolFiveEquiv (fun p => p.1 && (p.2.1 && p.2.2.1)) (Equiv.refl _) σ₂
  | ⟨4, _⟩, _ => []
  | ⟨n + 5, hk⟩, _ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 n) hk)

private def liftKnownStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) : FiniteOracleStep J ctl (Bool × I) :=
  let M : Matrix (Bool × I) (Bool × I) ℂ :=
    Matrix.kronecker (1 : Matrix Bool Bool ℂ) (U : Matrix I I ℂ)
  have hM : M ∈ Matrix.unitaryGroup (Bool × I) ℂ :=
    kronecker_mem_unitary (one_mem (Matrix.unitaryGroup Bool ℂ)) U.2
  .known ⟨M, hM⟩

private def compileStep {N d b w a_14 : ℕ} (hN : 0 < N) :
    FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)) →
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Bool × (Qubits a_14 × Fin (2 * N)))
  | .known U => [liftKnownStep U]
  | .query k adj w_step layout_step => compileQueryStep (d := d) hN k adj w_step layout_step
  | .controlledQuery k _ adj w_step layout_step =>
      compileControlledQueryStep (d := d) hN k adj w_step layout_step

private lemma query_perm_cond_perm_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {I_H : Type*} [Fintype I_H] [DecidableEq I_H]
    {w_step : ℕ} (e_top : I_H ≃ (α × β) × Fin w_step)
    (σ₁ σ₂ : Equiv.Perm (α × β)) (cond : α → Bool) (U : Matrix β β ℂ) (adj : Bool) :
    let M_base : Matrix (α × β) (α × β) ℂ :=
      permMat σ₂ * condOp cond U * permMat σ₁
    let e_step : I_H ≃ α × (β × Fin w_step) := e_top.trans (Equiv.prodAssoc α β (Fin w_step))
    let S₁ := e_top.trans ((Equiv.prodCongr σ₁ (Equiv.refl (Fin w_step))).trans e_top.symm)
    let S₂ := e_top.trans ((Equiv.prodCongr σ₂ (Equiv.refl (Fin w_step))).trans e_top.symm)
    (Matrix.kronecker (if adj then star M_base else M_base)
      (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_top e_top =
      if adj then
        permMat S₁.symm *
          (condOp cond (Matrix.kronecker (star U)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_step e_step *
          permMat S₂.symm
      else
        permMat S₂ *
          (condOp cond (Matrix.kronecker U
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_step e_step *
          permMat S₁ := by
  intro M_base e_step S₁ S₂
  have h1 : ∀ (σ : Equiv.Perm (α × β)),
      (Matrix.kronecker (permMat σ) (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_top e_top =
        permMat (e_top.trans ((Equiv.prodCongr σ (Equiv.refl (Fin w_step))).trans e_top.symm)) := by
    intro σ
    rw [kronecker_permMat_one, permMat_submatrix]
  have h2 : ∀ (V : Matrix β β ℂ),
      (Matrix.kronecker (condOp cond V) (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_top e_top =
        (condOp cond (Matrix.kronecker V (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix
          e_step e_step := by
    intro V
    rw [condOp_kronecker_one]
    rfl
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte, M_base]
    rw [kronecker_mul_one, kronecker_mul_one,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top, h1 σ₂, h2 U, h1 σ₁]
  · simp only [↓reduceIte, M_base, StarMul.star_mul, permMat_star, condOp_star, Matrix.mul_assoc]
    rw [kronecker_mul_one, kronecker_mul_one,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top, h1 σ₁.symm, h2 (star U), h1 σ₂.symm]
    simp only [S₁, S₂]
    rfl

private lemma controlled_query_perm_cond_perm_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {I_H : Type*} [Fintype I_H] [DecidableEq I_H]
    {w_step : ℕ} (e_top : I_H ≃ Bool × ((α × β) × Fin w_step))
    (σ₁ σ₂ : Equiv.Perm (α × β)) (cond : α → Bool) (U : Matrix β β ℂ) (adj : Bool) :
    let M_base : Matrix (α × β) (α × β) ℂ :=
      permMat σ₂ * condOp cond U * permMat σ₁
    let e_step : I_H ≃ (Bool × α) × (β × Fin w_step) :=
      e_top.trans ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc α β (Fin w_step))).trans
        (Equiv.prodAssoc Bool α (β × Fin w_step)).symm)
    let S₁ := e_top.trans
      ((ctlPerm (Equiv.prodCongr σ₁ (Equiv.refl (Fin w_step)))).trans e_top.symm)
    let S₂ := e_top.trans
      ((ctlPerm (Equiv.prodCongr σ₂ (Equiv.refl (Fin w_step)))).trans e_top.symm)
    (controlled (Matrix.kronecker (if adj then star M_base else M_base)
      (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_top e_top =
      if adj then
        permMat S₁.symm *
          (condOp (fun p : Bool × α => p.1 && cond p.2)
            (Matrix.kronecker (star U) (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix
              e_step e_step *
          permMat S₂.symm
      else
        permMat S₂ *
          (condOp (fun p : Bool × α => p.1 && cond p.2)
            (Matrix.kronecker U (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix
              e_step e_step *
          permMat S₁ := by
  intro M_base e_step S₁ S₂
  have h1 : ∀ (σ : Equiv.Perm (α × β)),
      (controlled (Matrix.kronecker (permMat σ) (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix
          e_top e_top =
        permMat (e_top.trans ((ctlPerm (Equiv.prodCongr σ (Equiv.refl (Fin w_step)))).trans
          e_top.symm)) := by
    intro σ
    rw [kronecker_permMat_one, controlled_permMat, permMat_submatrix]
  have h2 : ∀ (V : Matrix β β ℂ),
      (controlled (Matrix.kronecker (condOp cond V) (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix
          e_top e_top =
        (condOp (fun p : Bool × α => p.1 && cond p.2)
          (Matrix.kronecker V (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_step e_step := by
    intro V
    rw [condOp_kronecker_one]
    ext x₁ x₂
    simp only [Matrix.submatrix_apply, controlled, Matrix.of_apply, condOp, kronecker_apply',
      Matrix.one_apply, e_step, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply]
    cases h1b : (e_top x₁).1 <;> cases h2b : (e_top x₂).1
    · by_cases ha : (e_top x₁).2.1.1 = (e_top x₂).2.1.1 <;>
        by_cases hb : (e_top x₁).2.1.2 = (e_top x₂).2.1.2 <;>
        by_cases hw : (e_top x₁).2.2 = (e_top x₂).2.2 <;>
        simp [h1b, h2b, ha, hb, hw, Prod.ext_iff]
    · simp [h1b, h2b]
    · simp [h1b, h2b]
    · by_cases ha : (e_top x₁).2.1.1 = (e_top x₂).2.1.1 <;>
        by_cases hb : (e_top x₁).2.1.2 = (e_top x₂).2.1.2 <;>
        by_cases hw : (e_top x₁).2.2 = (e_top x₂).2.2 <;>
        simp [h1b, h2b, ha, hb, hw, Prod.ext_iff]
  have hsymm_ctl : ∀ (σ : Equiv.Perm (α × β)),
      (ctlPerm (Equiv.prodCongr σ (Equiv.refl (Fin w_step)))).symm =
        ctlPerm (Equiv.prodCongr σ.symm (Equiv.refl (Fin w_step))) := fun σ => by
    ext ⟨b, ⟨x, w⟩⟩ <;> cases b <;> rfl
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte, M_base]
    rw [kronecker_mul_one, kronecker_mul_one, controlled_mul_matrix, controlled_mul_matrix,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top, h1 σ₂, h2 U, h1 σ₁]
  · simp only [↓reduceIte, M_base, StarMul.star_mul, permMat_star, condOp_star, Matrix.mul_assoc]
    rw [kronecker_mul_one, kronecker_mul_one, controlled_mul_matrix, controlled_mul_matrix,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top,
      ← Matrix.submatrix_mul_equiv _ _ e_top e_top e_top, h1 σ₁.symm, h2 (star U), h1 σ₂.symm]
    simp only [S₁, S₂]
    congr 2

private lemma submatrix_kronecker_one_assoc {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {I J : Type*} (e₀ : J ≃ α) (e₁ : I ≃ J × γ) (M : Matrix α α ℂ) :
    (Matrix.kronecker (M.submatrix e₀ e₀) (1 : Matrix γ γ ℂ)).submatrix e₁ e₁ =
      (Matrix.kronecker M (1 : Matrix γ γ ℂ)).submatrix
        (e₁.trans (Equiv.prodCongr e₀ (Equiv.refl γ)))
        (e₁.trans (Equiv.prodCongr e₀ (Equiv.refl γ))) := by
  ext x y; rfl

private lemma controlled_submatrix_kronecker_one_assoc {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {I J : Type*} [DecidableEq J] (e₀ : J ≃ α) (e₁ : I ≃ Bool × (J × γ)) (M : Matrix α α ℂ) :
    (controlled (Matrix.kronecker (M.submatrix e₀ e₀) (1 : Matrix γ γ ℂ))).submatrix e₁ e₁ =
      (controlled (Matrix.kronecker M (1 : Matrix γ γ ℂ))).submatrix
        (e₁.trans (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr e₀ (Equiv.refl γ))))
        (e₁.trans (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr e₀ (Equiv.refl γ)))) := by
  ext x y
  simp only [Matrix.submatrix_apply, controlled, Matrix.of_apply, kronecker_apply', Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply]
  cases hb1 : (e₁ x).1 <;> cases hb2 : (e₁ y).1 <;>
    by_cases hw : (e₁ x).2.2 = (e₁ y).2.2 <;>
    simp [hb1, hb2, hw, e₀.injective.eq_iff, Prod.ext_iff]

private lemma compileStep_mulVec_false {N d b w a_14 : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (step : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (x : Qubits a_14 × Fin (2 * N)) :
    (compileStep (d := d) hN step).unitary O *ᵥ eb (false, x) =
      ∑ y : Qubits a_14 × Fin (2 * N),
        step.mat (simO (d := d) hN O) y x • eb (false, y) := by
  cases step with
  | known U =>
      simp only [compileStep, liftKnownStep, circuit_unitary_single, FiniteOracleStep.mat]
      ext ⟨b', y⟩
      rw [mulVec_eb, Finset.sum_apply, kronecker_apply', Matrix.one_apply]
      simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
      cases b'
      · simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy; simp [hzy.symm]
        · intro hy; exact False.elim (hy (Finset.mem_univ _))
      · simp
  | query k adj w_step layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileStep, compileQueryStep, FiniteOracleStep.mat]
        let e0 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨0, hk⟩ ≃
            (Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0 := e0Equiv hN
        let s1 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_pre0 N d
        let s2 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_post0 N
        let e_reg := layout_step.trans (Equiv.prodCongr e0 (Equiv.refl (Fin w_step)))
        have hsim : simO (d := d) hN O ⟨0, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1).submatrix
              e0 e0 := rfl
        have hmat : (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨0, hk⟩)
              else simO (d := d) hN O ⟨0, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step =
            (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact submatrix_kronecker_one_assoc e0 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
          · exact submatrix_kronecker_one_assoc e0 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1))
        conv_rhs =>
          rw [hmat, query_perm_cond_perm_eq e_reg s1 s2
            (fun p : Bool × Bool => p.1 && !p.2) (O 0) adj]
        cases adj <;> exact simOneQuery_mulVec_false O 0 _ _ boolPairEquiv _ _ _ x
      · dsimp only [compileStep, compileQueryStep, FiniteOracleStep.mat]
        let e1 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨1, hk⟩ ≃
            (Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1 := e1Equiv2 hN b
        let s1 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          Equiv.refl _
        let s2 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          flipT01 (Nat.clog 2 N) b
        let e_reg := layout_step.trans (Equiv.prodCongr e1 (Equiv.refl (Fin w_step)))
        have hsim : simO (d := d) hN O ⟨1, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) *
              permMat s1).submatrix e1 e1 := by
          simp only [simO, simO1, s1, permMat_refl, Matrix.mul_one]; rfl
        have hmat : (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨1, hk⟩)
              else simO (d := d) hN O ⟨1, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step =
            (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact submatrix_kronecker_one_assoc e1 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
          · exact submatrix_kronecker_one_assoc e1 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1))
        have hS1 : e_reg.trans ((Equiv.prodCongr s1 (Equiv.refl (Fin w_step))).trans
            e_reg.symm) = Equiv.refl _ := Equiv.ext fun p => by simp [s1]
        cases adj
        · conv_rhs =>
            rw [hmat, query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) false,
              if_neg (by decide), hS1]
          exact simOneQuery_mulVec_false O 1 false _ boolQuadEquiv (fun p => p.1 && p.2.1)
            (Equiv.refl _) _ x
        · conv_rhs =>
            rw [hmat, query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) true,
              if_pos rfl, hS1, Equiv.refl_symm]
          exact simOneQuery_mulVec_false O 1 true _ boolQuadEquiv (fun p => p.1 && p.2.1)
            _ (Equiv.refl _) x
      · dsimp only [compileStep, compileQueryStep, FiniteOracleStep.mat]
        let e0 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨2, hk⟩ ≃
            (Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0 := e0Equiv hN
        let s1 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_pre0 N d
        let s2 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_post0 N
        let e_reg := layout_step.trans (Equiv.prodCongr e0 (Equiv.refl (Fin w_step)))
        have hsim : simO (d := d) hN O ⟨2, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1).submatrix
              e0 e0 := rfl
        have hmat : (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨2, hk⟩)
              else simO (d := d) hN O ⟨2, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step =
            (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact submatrix_kronecker_one_assoc e0 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
          · exact submatrix_kronecker_one_assoc e0 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1))
        conv_rhs =>
          rw [hmat, query_perm_cond_perm_eq e_reg s1 s2
            (fun p : Bool × Bool => p.1 && !p.2) (O 0) adj]
        cases adj <;> exact simOneQuery_mulVec_false O 0 _ _ boolPairEquiv _ _ _ x
      · dsimp only [compileStep, compileQueryStep, FiniteOracleStep.mat]
        let e1 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨3, hk⟩ ≃
            (Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1 := e1Equiv2 hN b
        let s1 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          Equiv.refl _
        let s2 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          flipT01 (Nat.clog 2 N) b
        let e_reg := layout_step.trans (Equiv.prodCongr e1 (Equiv.refl (Fin w_step)))
        have hsim : simO (d := d) hN O ⟨3, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) *
              permMat s1).submatrix e1 e1 := by
          simp only [simO, simO1, s1, permMat_refl, Matrix.mul_one]; rfl
        have hmat : (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨3, hk⟩)
              else simO (d := d) hN O ⟨3, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step =
            (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact submatrix_kronecker_one_assoc e1 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
          · exact submatrix_kronecker_one_assoc e1 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1))
        have hS1 : e_reg.trans ((Equiv.prodCongr s1 (Equiv.refl (Fin w_step))).trans
            e_reg.symm) = Equiv.refl _ := Equiv.ext fun p => by simp [s1]
        cases adj
        · conv_rhs =>
            rw [hmat, query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) false,
              if_neg (by decide), hS1]
          exact simOneQuery_mulVec_false O 1 false _ boolQuadEquiv (fun p => p.1 && p.2.1)
            (Equiv.refl _) _ x
        · conv_rhs =>
            rw [hmat, query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) true,
              if_pos rfl, hS1, Equiv.refl_symm]
          exact simOneQuery_mulVec_false O 1 true _ boolQuadEquiv (fun p => p.1 && p.2.1)
            _ (Equiv.refl _) x
      · simp only [compileStep, compileQueryStep, circuit_unitary_nil, Matrix.one_mulVec,
          FiniteOracleStep.mat, simO]
        have hst : (if adj then star (1 : Matrix (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 4)
              (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 4) ℂ) else 1) = 1 := by
          cases adj <;> simp
        rw [hst, kronecker_one_one, Matrix.submatrix_one_equiv]
        symm
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))
  | controlledQuery k _ adj w_step layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileStep, compileControlledQueryStep, FiniteOracleStep.mat]
        let e0 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨0, hk⟩ ≃
            (Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0 := e0Equiv hN
        let s1 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_pre0 N d
        let s2 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_post0 N
        let e_reg := layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr e0 (Equiv.refl (Fin w_step))))
        have hsim : simO (d := d) hN O ⟨0, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1).submatrix
              e0 e0 := rfl
        have hmat : (controlled (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨0, hk⟩)
              else simO (d := d) hN O ⟨0, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step =
            (controlled (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact controlled_submatrix_kronecker_one_assoc e0 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
          · exact controlled_submatrix_kronecker_one_assoc e0 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1))
        conv_rhs =>
          rw [hmat, controlled_query_perm_cond_perm_eq e_reg s1 s2
            (fun p : Bool × Bool => p.1 && !p.2) (O 0) adj]
        cases adj <;> exact simOneQuery_mulVec_false O 0 _ _ boolTripleEquiv _ _ _ x
      · dsimp only [compileStep, compileControlledQueryStep, FiniteOracleStep.mat]
        let e1 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨1, hk⟩ ≃
            (Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1 := e1Equiv2 hN b
        let s1 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          Equiv.refl _
        let s2 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          flipT01 (Nat.clog 2 N) b
        let e_reg := layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr e1 (Equiv.refl (Fin w_step))))
        have hsim : simO (d := d) hN O ⟨1, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) *
              permMat s1).submatrix e1 e1 := by
          simp only [simO, simO1, s1, permMat_refl, Matrix.mul_one]; rfl
        have hmat : (controlled (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨1, hk⟩)
              else simO (d := d) hN O ⟨1, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step =
            (controlled (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact controlled_submatrix_kronecker_one_assoc e1 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
          · exact controlled_submatrix_kronecker_one_assoc e1 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1))
        have hS1 : e_reg.trans ((ctlPerm (Equiv.prodCongr s1 (Equiv.refl (Fin w_step)))).trans
            e_reg.symm) = Equiv.refl _ := Equiv.ext fun p => by
          simp only [Equiv.trans_apply, Equiv.refl_apply]
          rcases h : e_reg p with ⟨b0, y0⟩
          have hb : e_reg.symm (b0, y0) = p := by rw [← h, Equiv.symm_apply_apply]
          cases b0
          · simp [ctlPerm, hb]
          · simp [ctlPerm, s1, hb]
        cases adj
        · conv_rhs =>
            rw [hmat, controlled_query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) false,
              if_neg (by decide), hS1]
          exact simOneQuery_mulVec_false O 1 false _ boolFiveEquiv _ (Equiv.refl _) _ x
        · conv_rhs =>
            rw [hmat, controlled_query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) true,
              if_pos rfl, hS1, Equiv.refl_symm]
          exact simOneQuery_mulVec_false O 1 true _ boolFiveEquiv _ _ (Equiv.refl _) x
      · dsimp only [compileStep, compileControlledQueryStep, FiniteOracleStep.mat]
        let e0 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨2, hk⟩ ≃
            (Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0 := e0Equiv hN
        let s1 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_pre0 N d
        let s2 : Equiv.Perm ((Bool × Bool) × OptimalQLSP.OracleRegisters N b w 0) := σ_post0 N
        let e_reg := layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr e0 (Equiv.refl (Fin w_step))))
        have hsim : simO (d := d) hN O ⟨2, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1).submatrix
              e0 e0 := rfl
        have hmat : (controlled (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨2, hk⟩)
              else simO (d := d) hN O ⟨2, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step =
            (controlled (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact controlled_submatrix_kronecker_one_assoc e0 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1)
          · exact controlled_submatrix_kronecker_one_assoc e0 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool => p.1 && !p.2) (O 0) * permMat s1))
        conv_rhs =>
          rw [hmat, controlled_query_perm_cond_perm_eq e_reg s1 s2
            (fun p : Bool × Bool => p.1 && !p.2) (O 0) adj]
        cases adj <;> exact simOneQuery_mulVec_false O 0 _ _ boolTripleEquiv _ _ _ x
      · dsimp only [compileStep, compileControlledQueryStep, FiniteOracleStep.mat]
        let e1 : OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 ⟨3, hk⟩ ≃
            (Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1 := e1Equiv2 hN b
        let s1 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          Equiv.refl _
        let s2 : Equiv.Perm ((Bool × Bool × Bool × Bool) × OptimalQLSP.OracleRegisters N b w 1) :=
          flipT01 (Nat.clog 2 N) b
        let e_reg := layout_step.trans (Equiv.prodCongr (Equiv.refl Bool)
          (Equiv.prodCongr e1 (Equiv.refl (Fin w_step))))
        have hsim : simO (d := d) hN O ⟨3, hk⟩ =
            (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) *
              permMat s1).submatrix e1 e1 := by
          simp only [simO, simO1, s1, permMat_refl, Matrix.mul_one]; rfl
        have hmat : (controlled (Matrix.kronecker (if adj then star (simO (d := d) hN O ⟨3, hk⟩)
              else simO (d := d) hN O ⟨3, hk⟩)
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step =
            (controlled (Matrix.kronecker (if adj then star (permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              else permMat s2 *
                condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
              (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix e_reg e_reg := by
          rw [hsim]
          cases adj
          · exact controlled_submatrix_kronecker_one_assoc e1 layout_step
              (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1)
          · exact controlled_submatrix_kronecker_one_assoc e1 layout_step
              (star (permMat s2 * condOp (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) * permMat s1))
        have hS1 : e_reg.trans ((ctlPerm (Equiv.prodCongr s1 (Equiv.refl (Fin w_step)))).trans
            e_reg.symm) = Equiv.refl _ := Equiv.ext fun p => by
          simp only [Equiv.trans_apply, Equiv.refl_apply]
          rcases h : e_reg p with ⟨b0, y0⟩
          have hb : e_reg.symm (b0, y0) = p := by rw [← h, Equiv.symm_apply_apply]
          cases b0
          · simp [ctlPerm, hb]
          · simp [ctlPerm, s1, hb]
        cases adj
        · conv_rhs =>
            rw [hmat, controlled_query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) false,
              if_neg (by decide), hS1]
          exact simOneQuery_mulVec_false O 1 false _ boolFiveEquiv _ (Equiv.refl _) _ x
        · conv_rhs =>
            rw [hmat, controlled_query_perm_cond_perm_eq e_reg s1 s2
              (fun p : Bool × Bool × Bool × Bool => p.1 && p.2.1) (O 1) true,
              if_pos rfl, hS1, Equiv.refl_symm]
          exact simOneQuery_mulVec_false O 1 true _ boolFiveEquiv _ _ (Equiv.refl _) x
      · simp only [compileStep, compileControlledQueryStep, circuit_unitary_nil, Matrix.one_mulVec,
          FiniteOracleStep.mat, simO]
        have hst : (if adj then star (1 : Matrix (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 4)
              (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 4) ℂ) else 1) = 1 := by
          cases adj <;> simp
        rw [hst, kronecker_one_one, controlled_one, Matrix.submatrix_one_equiv]
        symm
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))

private lemma compileCircuit_mid_mulVec_false {N d b w a_14 : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (x : Qubits a_14 × Fin (2 * N)) :
    FiniteOracleCircuit.unitary (c_14.flatMap (compileStep (d := d) (w := w) hN)) O *ᵥ eb (false, x) =
      ∑ y : Qubits a_14 × Fin (2 * N),
        c_14.unitary (simO (d := d) hN O) y x • eb (false, y) := by
  induction c_14 generalizing x with
  | nil =>
      simp only [List.flatMap_nil, circuit_unitary_nil, Matrix.one_mulVec, Matrix.one_apply]
      symm
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
  | cons s cs ih =>
      simp only [List.flatMap_cons, circuit_mulVec_append]
      rw [compileStep_mulVec_false hN O s x, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, ih, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [circuit_unitary_cons, Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [smul_smul]
      congr 1
      exact mul_comm _ _

private lemma compileStep_steps_oracleUnitary {N d b w a_14 : ℕ} (hN : 0 < N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (hO0 : O 0 ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w 0) ℂ)
    (hO1 : O 1 ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w 1) ℂ)
    (step : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N))) :
    ∀ s ∈ compileStep (d := d) hN step, stepOracleUnitary O s := by
  cases step with
  | known U => intro s hs; simp [compileStep, liftKnownStep] at hs; subst hs; trivial
  | query k adj w_step layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileStep, compileQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO0
      · dsimp only [compileStep, compileQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO1
      · dsimp only [compileStep, compileQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO0
      · dsimp only [compileStep, compileQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO1
      · intro s hs; simp [compileStep, compileQueryStep] at hs
  | controlledQuery k _ adj w_step layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileStep, compileControlledQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO0
      · dsimp only [compileStep, compileControlledQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO1
      · dsimp only [compileStep, compileControlledQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO0
      · dsimp only [compileStep, compileControlledQueryStep]; cases adj <;> exact simOneQuery_steps_oracleUnitary _ _ _ _ _ _ _ hO1
      · intro s hs; simp [compileStep, compileControlledQueryStep] at hs

private lemma compileStep_matrixQueries_le {N d b w a_14 : ℕ} (hN : 0 < N)
    (step : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N))) :
    matrixQueries (compileStep (d := d) (w := w) hN step) ≤
      matrixQueries ([step] : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0)
        (fun _ => true) (Qubits a_14 × Fin (2 * N))) := by
  cases step with
  | known U => simp [compileStep, liftKnownStep, matrixQueries, FiniteOracleCircuit.queryCount]
  | query k adj w_step layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · cases adj <;> simp [compileStep, compileQueryStep, matrixQueries, simOneQuery, cqueryOnCond,
          FiniteOracleCircuit.queryCount]
      · cases adj <;> simp [compileStep, compileQueryStep, matrixQueries, simOneQuery, cqueryOnCond,
          FiniteOracleCircuit.queryCount]
      · cases adj <;> simp [compileStep, compileQueryStep, matrixQueries, simOneQuery, cqueryOnCond,
          FiniteOracleCircuit.queryCount]
      · cases adj <;> simp [compileStep, compileQueryStep, matrixQueries, simOneQuery, cqueryOnCond,
          FiniteOracleCircuit.queryCount]
      · simp [compileStep, compileQueryStep, matrixQueries, FiniteOracleCircuit.queryCount]
  | controlledQuery k _ adj w_step layout_step =>
      rcases k with ⟨kval, hk⟩
      rcases (by omega : kval = 0 ∨ kval = 1 ∨ kval = 2 ∨ kval = 3 ∨ kval = 4) with
        rfl | rfl | rfl | rfl | rfl
      · cases adj <;> simp [compileStep, compileControlledQueryStep, matrixQueries, simOneQuery,
          cqueryOnCond, FiniteOracleCircuit.queryCount]
      · cases adj <;> simp [compileStep, compileControlledQueryStep, matrixQueries, simOneQuery,
          cqueryOnCond, FiniteOracleCircuit.queryCount]
      · cases adj <;> simp [compileStep, compileControlledQueryStep, matrixQueries, simOneQuery,
          cqueryOnCond, FiniteOracleCircuit.queryCount]
      · cases adj <;> simp [compileStep, compileControlledQueryStep, matrixQueries, simOneQuery,
          cqueryOnCond, FiniteOracleCircuit.queryCount]
      · simp [compileStep, compileControlledQueryStep, matrixQueries, FiniteOracleCircuit.queryCount]

private def relabelStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) : FiniteOracleStep J ctl I → FiniteOracleStep J ctl I'
  | .known U => .known ⟨(U : Matrix I I ℂ).submatrix e e, submatrix_mem_unitary e U.2⟩
  | .query k adj w layout => .query k adj w (e.trans layout)
  | .controlledQuery k hk adj w layout => .controlledQuery k hk adj w (e.trans layout)

private def relabelCircuit {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J ctl I) : FiniteOracleCircuit J ctl I' :=
  c.map (relabelStep e)

private lemma relabelStep_mat {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (s : FiniteOracleStep J ctl I) :
    (relabelStep e s).mat O = (s.mat O).submatrix e e := by
  cases s <;> rfl

private lemma relabelCircuit_unitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (relabelCircuit e c).unitary O = (c.unitary O).submatrix e e := by
  induction c with
  | nil => simp [relabelCircuit, circuit_unitary_nil, Matrix.submatrix_one_equiv]
  | cons s cs ih =>
      simp only [relabelCircuit, List.map_cons] at ih ⊢
      rw [circuit_unitary_cons, circuit_unitary_cons, ih, relabelStep_mat,
        Matrix.submatrix_mul_equiv _ _ e e e]

private lemma relabelCircuit_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J ctl I) (k : Fin r) :
    (relabelCircuit e c).queryCount k = c.queryCount k := by
  unfold relabelCircuit FiniteOracleCircuit.queryCount
  rw [List.countP_map]
  refine List.countP_congr fun s _ => ?_
  dsimp only [Function.comp_def]
  cases s <;> rfl

private lemma relabelCircuit_steps_oracleUnitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J ctl I)
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ} (hc : ∀ s ∈ c, stepOracleUnitary O s) :
    ∀ s ∈ relabelCircuit e c, stepOracleUnitary O s := by
  intro s hs
  unfold relabelCircuit at hs
  rw [List.mem_map] at hs
  rcases hs with ⟨s0, hs0, rfl⟩
  have h0 := hc s0 hs0
  cases s0 <;> exact h0

private def eOuter (N a_14 : ℕ) :
    Qubits (2 + a_14) × Fin N ≃ Bool × (Qubits a_14 × Fin (2 * N)) where
  toFun p :=
    let q := qubitsAppendEquiv 2 a_14 p.1
    (q.1 1, (q.2, (e2N N).symm (q.1 0, p.2)))
  invFun r :=
    let bi := e2N N r.2.2
    ((qubitsAppendEquiv 2 a_14).symm (![bi.1, r.1], r.2.1), bi.2)
  left_inv p := by
    rcases p with ⟨q, i⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    simp only [Prod.mk.injEq, and_true]
    have h2 : ![((qubitsAppendEquiv 2 a_14 q).1 0), ((qubitsAppendEquiv 2 a_14 q).1 1)] =
        (qubitsAppendEquiv 2 a_14 q).1 := by
      funext k; fin_cases k <;> rfl
    rw [h2]
    exact (qubitsAppendEquiv 2 a_14).symm_apply_apply q
  right_inv r := by
    rcases r with ⟨b1, ⟨qa, idx⟩⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    simp

private lemma eOuter_zeroAnc (N a_14 : ℕ) (i : Fin N) :
    eOuter N a_14 (zeroAnc (2 + a_14), i) =
      (false, (zeroAnc a_14, (e2N N).symm (false, i))) := by
  apply Prod.ext rfl
  apply Prod.ext
  · funext k; rfl
  · rfl

private lemma compileCircuit_matrixQueries_le {N d b w a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N))) :
    matrixQueries (relabelCircuit (eOuter N a_14) (c_14.flatMap (compileStep (d := d) (w := w) hN))) ≤
      matrixQueries c_14 := by
  have hrelabel : matrixQueries (relabelCircuit (eOuter N a_14)
      (c_14.flatMap (compileStep (d := d) (w := w) hN))) =
      matrixQueries (c_14.flatMap (compileStep (d := d) (w := w) hN)) := by
    unfold matrixQueries
    rw [relabelCircuit_queryCount, relabelCircuit_queryCount, relabelCircuit_queryCount,
      relabelCircuit_queryCount]
  rw [hrelabel]
  clear hrelabel
  induction c_14 with
  | nil => simp [matrixQueries, FiniteOracleCircuit.queryCount]
  | cons s cs ih =>
      simp only [List.flatMap_cons]
      have hmq_app : ∀ (c₁ c₂ : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
          (Bool × (Qubits a_14 × Fin (2 * N)))),
          matrixQueries (c₁ ++ c₂) = matrixQueries c₁ + matrixQueries c₂ := fun c₁ c₂ => by
        unfold matrixQueries
        rw [circuit_queryCount_append, circuit_queryCount_append, circuit_queryCount_append,
          circuit_queryCount_append]
        ring
      have hmq_cons : matrixQueries (s :: cs) =
          matrixQueries ([s] : FiniteOracleCircuit _ (fun _ => true) _) + matrixQueries cs := by
        unfold matrixQueries FiniteOracleCircuit.queryCount
        simp only [List.countP_cons, List.countP_nil]
        omega
      rw [hmq_app, hmq_cons]
      exact Nat.add_le_add (compileStep_matrixQueries_le hN s) ih

end Theorem2Proof

open scoped Matrix ComplexConjugate ENNReal ComplexOrder in
open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ C ∧
      ∀ (N d b w : ℕ) (decode : Qubits b → ℂ) (eta : ℝ), 0 < N → 1 ≤ d → d ≤ N →
        0 < eta → eta < 1 / 2 →
        ∃ (a : ℕ) (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
            (Qubits a × Fin N)),
          (matrixQueries c : ℝ) ≤ C * Real.sqrt d * Real.log (2 / eta) ∧
          ∀ (H : Matrix (Fin N) (Fin N) ℂ)
            (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
              (OptimalQLSP.OracleRegisters N b w k) ℂ),
            H.IsHermitian → IsSparse H d → specNorm H ≤ 1 →
            LinearSystemAccess.IsTwoSidedSparseAccess H d decode (O 0) (O 2) (O 1) (O 3) →
            IsBlockEncoding (zeroAnc a) (c.unitary O) alpha eta H := by
  obtain ⟨C_14, hC_14_pos, alpha_14, halpha_14_pos, halpha_14_le, h_14⟩ :=
    QAlgorithms.OptimalQLSPPaper.lemma_14 4 (by norm_num)
  let alpha : ℝ := alpha_14 / 2
  let C : ℝ := 2 * C_14
  have halpha_pos : 0 < alpha := by dsimp [alpha]; linarith
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have halpha_le_C : alpha ≤ C := by dsimp [alpha, C]; linarith
  refine ⟨C, hC_pos, alpha, halpha_pos, halpha_le_C, ?_⟩
  intro N d b w decode eta hN hd1 hdN heta_pos heta_half
  obtain ⟨a_14, c_14, hq_14, hbe_14⟩ :=
    h_14 (2 * N) (d + 1) (b + 2) 0 (Theorem2Proof.decode2 decode) eta
      (by omega) (by omega) (by omega) heta_pos heta_half
  let a : ℕ := 2 + a_14
  let c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a × Fin N) :=
    Theorem2Proof.relabelCircuit (Theorem2Proof.eOuter N a_14)
      (c_14.flatMap (Theorem2Proof.compileStep (d := d) hN))
  refine ⟨a, c, ?_, ?_⟩
  · have hq_nat : matrixQueries c ≤ matrixQueries c_14 :=
      Theorem2Proof.compileCircuit_matrixQueries_le hN c_14
    have hq_real : (matrixQueries c : ℝ) ≤ (matrixQueries c_14 : ℝ) := by
      exact_mod_cast hq_nat
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hsqrt_le : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      have h1 : ((d + 1 : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by push_cast; linarith
      calc Real.sqrt ((d + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (2 ^ 2 * (d : ℝ)) := by norm_num
        _ = 2 * Real.sqrt (d : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hlog_nn : 0 ≤ Real.log (2 / eta) := by
      have hgt : 1 < 2 / eta := by rw [lt_div_iff₀ heta_pos]; linarith
      exact (Real.log_pos hgt).le
    calc (matrixQueries c : ℝ)
        ≤ (matrixQueries c_14 : ℝ) := hq_real
      _ ≤ C_14 * Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.log (2 / eta) := hq_14
      _ ≤ C_14 * (2 * Real.sqrt (d : ℝ)) * Real.log (2 / eta) := by
          apply mul_le_mul_of_nonneg_right _ hlog_nn
          exact mul_le_mul_of_nonneg_left hsqrt_le hC_14_pos.le
      _ = C * Real.sqrt (d : ℝ) * Real.log (2 / eta) := by
          dsimp [C]; ring
  · intro H O hH hsp hH_norm haccess
    have hO0 : O 0 ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w 0) ℂ :=
      haccess.2.2.2.1.1
    have hO1 : O 1 ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w 1) ℂ :=
      haccess.2.2.2.2.1.1
    have hmid_unit : ∀ s ∈ c_14.flatMap (Theorem2Proof.compileStep (d := d) hN),
        Theorem2Proof.stepOracleUnitary O s := by
      intro s hs
      rw [List.mem_flatMap] at hs
      rcases hs with ⟨s0, _, hs_in⟩
      exact Theorem2Proof.compileStep_steps_oracleUnitary hN O hO0 hO1 s0 s hs_in
    have hc_unit : c.unitary O ∈ Matrix.unitaryGroup (Qubits a × Fin N) ℂ :=
      Theorem2Proof.circuit_unitary_mem_unitaryGroup c
        (Theorem2Proof.relabelCircuit_steps_oracleUnitary (Theorem2Proof.eOuter N a_14) _ hmid_unit)
    refine ⟨hc_unit, ?_⟩
    have hKH_unit : IsUnit (Theorem2Proof.KH H) := (Theorem2Proof.KH_isUnit_and_inv H).1
    have hKH_herm : (Theorem2Proof.KH H).IsHermitian := Theorem2Proof.KH_isHermitian hH
    have hKH_sp : IsSparse (Theorem2Proof.KH H) (d + 1) := Theorem2Proof.KH_isSparse hH hsp
    have hKH_norm : specNorm (Theorem2Proof.KH H) ≤ 1 := Theorem2Proof.KH_specNorm_le hH_norm
    have hKH_inv_norm : specNorm (Theorem2Proof.KH H)⁻¹ ≤ 4 :=
      Theorem2Proof.KH_inv_specNorm_le hH_norm
    let O' := Theorem2Proof.simO (d := d) hN O
    have hKH_access : LinearSystemAccess.IsTwoSidedSparseAccess (Theorem2Proof.KH H) (d + 1)
        (Theorem2Proof.decode2 decode) (O' 0) (O' 2) (O' 1) (O' 3) :=
      Theorem2Proof.simO_isTwoSidedSparseAccess hN hd1 hdN H hH decode O haccess
    have hBE_KH := hbe_14 (Theorem2Proof.KH H) O' hKH_unit hKH_herm hKH_sp hKH_norm
      hKH_inv_norm hKH_access
    let f : Fin N ↪ Fin (2 * N) :=
      ⟨fun i => (Theorem2Proof.e2N N).symm (false, i),
       fun i j h => congrArg Prod.snd ((Theorem2Proof.e2N N).symm.injective h)⟩
    let E : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
      (alpha_14 : ℂ) • (Matrix.of fun p q => c_14.unitary O' (zeroAnc a_14, p) (zeroAnc a_14, q)) -
        (Theorem2Proof.KH H)⁻¹
    have hE_norm : specNorm E ≤ eta := hBE_KH.2
    have hsub_norm : specNorm (E.submatrix f f) ≤ eta :=
      le_trans (Theorem2Proof.specNorm_submatrix_inj_le f E) hE_norm
    have hentry : ∀ i j : Fin N,
        c.unitary O (zeroAnc a, i) (zeroAnc a, j) =
          c_14.unitary O' (zeroAnc a_14, f i) (zeroAnc a_14, f j) := by
      intro i j
      dsimp [c]
      rw [Theorem2Proof.relabelCircuit_unitary, Matrix.submatrix_apply,
        Theorem2Proof.eOuter_zeroAnc, Theorem2Proof.eOuter_zeroAnc,
        ← Theorem2Proof.mulVec_eb
          (FiniteOracleCircuit.unitary (c_14.flatMap (Theorem2Proof.compileStep (d := d) (w := w) hN)) O)]
      conv_lhs =>
        rw [Theorem2Proof.compileCircuit_mid_mulVec_false hN O c_14
            (zeroAnc a_14, (Theorem2Proof.e2N N).symm (false, j)),
          Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Theorem2Proof.eb_apply]
      rw [Finset.sum_eq_single (zeroAnc a_14, (Theorem2Proof.e2N N).symm (false, i))]
      · simp [f, O']; rfl
      · intro y _ hy
        have hne : (false, (zeroAnc a_14, (Theorem2Proof.e2N N).symm (false, i))) ≠ (false, y) :=
          fun h => hy (congrArg Prod.snd h).symm
        simp [hne]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    have hsub_eq : E.submatrix f f =
        (2 : ℂ) • (((alpha : ℂ) • (Matrix.of fun i j : Fin N =>
          c.unitary O (zeroAnc a, i) (zeroAnc a, j))) - H) := by
      ext i j
      simp only [E, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, hentry i j]
      have hKH_tl : (Theorem2Proof.KH H)⁻¹ (f i) (f j) = (2 : ℂ) * H i j := by
        have h := congrFun (congrFun (Theorem2Proof.KH_inv_topLeft H) i) j
        change (Theorem2Proof.KH H)⁻¹ ((Theorem2Proof.e2N N).symm (false, i))
          ((Theorem2Proof.e2N N).symm (false, j)) = (2 : ℂ) * H i j
        simpa [Matrix.submatrix_apply] using h
      rw [hKH_tl]
      have halpha_eq : (alpha_14 : ℂ) = (2 : ℂ) * (alpha : ℂ) := by
        dsimp [alpha]; push_cast; ring
      rw [halpha_eq]
      ring
    rw [hsub_eq, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
      Theorem2Proof.specNorm_real_smul (by norm_num : (0 : ℝ) ≤ 2)] at hsub_norm
    linarith
