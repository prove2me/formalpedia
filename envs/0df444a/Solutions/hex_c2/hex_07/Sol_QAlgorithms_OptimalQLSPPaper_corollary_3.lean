-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.corollary_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T22:10:29.573342+00:00
-- url     : https://prove2.me/submissions/13faf942-3616-4bb6-b204-cc2c50093e59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Theorems.hex_f8.hex_3b.Thm_QAlgorithms_OptimalQLSPPaper_lemma_14
import Theorems.hex_af.hex_34.Thm_QAlgorithms_OptimalQLSPPaper_robust_oaa

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace Corollary3Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Basic basis, permutation, unitary, and circuit helpers -/

private def eb {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ :=
  Pi.single x (1 : ℂ)

private lemma eb_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    eb x y = if y = x then 1 else 0 := by
  simp [eb, Pi.single_apply]

private lemma mulVec_eb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : ι) :
    (M *ᵥ eb x) y = M y x := by
  simp [eb]

private lemma act_ket_eq_of_mulVec_eb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : ι) (h : M *ᵥ eb x = eb y) :
    act M (ket x) = ket y := by
  ext z
  change (M *ᵥ WithLp.ofLp (EuclideanSpace.single x (1 : ℂ))) z =
    (EuclideanSpace.single y (1 : ℂ) : EuclideanSpace ℂ ι) z
  have hof : WithLp.ofLp (EuclideanSpace.single x (1 : ℂ)) = eb x := by
    ext w
    simp [eb, Pi.single_apply]
  rw [hof, h]
  simp [eb, Pi.single_apply]

private lemma mulVec_eb_eq_of_act_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : ι) (h : act M (ket x) = ket y) :
    M *ᵥ eb x = eb y := by
  ext z
  have hz := congrArg (fun v : EuclideanSpace ℂ ι => v z) h
  change (M *ᵥ WithLp.ofLp (EuclideanSpace.single x (1 : ℂ))) z =
    (EuclideanSpace.single y (1 : ℂ) : EuclideanSpace ℂ ι) z at hz
  have hof : WithLp.ofLp (EuclideanSpace.single x (1 : ℂ)) = eb x := by
    ext w
    simp [eb, Pi.single_apply]
  rw [hof] at hz
  simpa [eb, Pi.single_apply] using hz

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

private lemma kronecker_apply' {l m n p R : Type*} [Mul R]
    (A : Matrix l m R) (B : Matrix n p R) (i : l × n) (j : m × p) :
    Matrix.kronecker A B i j = A i.1 j.1 * B i.2 j.2 :=
  Matrix.kroneckerMap_apply (· * ·) A B i j

private lemma kronecker_one_one (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix.kronecker (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [kronecker_apply']
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
    simp [Matrix.one_apply, ha, hb]

private lemma kronecker_mul_kronecker {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₂] [Fintype β₂]
    (A : Matrix α₁ α₂ ℂ) (B : Matrix β₁ β₂ ℂ)
    (C : Matrix α₂ α₃ ℂ) (D : Matrix β₂ β₃ ℂ) :
    Matrix.kronecker A B * Matrix.kronecker C D = Matrix.kronecker (A * C) (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kronecker_apply', Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private lemma kronecker_one_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.kronecker U (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup (α × β) ℂ :=
  Matrix.kronecker_mem_unitary hU (one_mem _)

private lemma one_kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix β β ℂ} (hU : U ∈ Matrix.unitaryGroup β ℂ) :
    Matrix.kronecker (1 : Matrix α α ℂ) U ∈ Matrix.unitaryGroup (α × β) ℂ :=
  Matrix.kronecker_mem_unitary (one_mem _) hU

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
      exact submatrix_mem_unitary layout (kronecker_one_mem_unitaryGroup hOk)
  | controlledQuery k _ adj w layout =>
      have hOk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
        cases adj <;> simp [stepOracleUnitary] at hs <;> simp [hs]
      exact submatrix_mem_unitary layout (controlled_mem_unitary (kronecker_one_mem_unitaryGroup hOk))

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

private lemma query_mulVec_eb {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (k : Fin r) (adj : Bool) (w : ℕ) (layout : I ≃ J k × Fin w) (x : I) :
    (FiniteOracleStep.query (allowControl := ctl) k adj w layout).mat O *ᵥ eb x =
      ∑ j' : J k, (if adj then star (O k) else O k) j' (layout x).1 •
        eb (layout.symm (j', (layout x).2)) := by
  ext y
  rw [mulVec_eb, Finset.sum_apply]
  dsimp only [FiniteOracleStep.mat]
  rw [Matrix.submatrix_apply, kronecker_apply', Matrix.one_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  by_cases hw : (layout y).2 = (layout x).2
  · rw [if_pos hw, mul_one, Finset.sum_eq_single (layout y).1]
    · have hy : y = layout.symm ((layout y).1, (layout x).2) := by
        apply layout.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext rfl hw
      rw [← hy]; simp
    · intro j' _ hj'
      have hne : y ≠ layout.symm (j', (layout x).2) := by
        intro h
        apply hj'
        have := congrArg (fun z => (layout z).1) h
        simpa using this.symm
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · rw [if_neg hw, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hne : y ≠ layout.symm (j', (layout x).2) := by
      intro h
      apply hw
      have := congrArg (fun z => (layout z).2) h
      simpa using this
    simp [hne]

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
        intro h2
        apply heq
        apply layout.injective
        exact Prod.ext (hy.trans hx.symm) h2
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
          intro h
          apply hj'
          have := congrArg (fun z => (layout z).2.1) h
          simpa using this.symm
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [if_neg hw, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : y ≠ layout.symm (true, (j', (layout x).2.2)) := by
        intro h
        apply hw
        have := congrArg (fun z => (layout z).2.2) h
        simpa using this
      simp [hne]
  · simp only [hy1, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hne : y ≠ layout.symm (true, (j', (layout x).2.2)) := by
      intro h
      apply hy1
      have := congrArg (fun z => (layout z).1) h
      simpa using this
    simp [hne]

private lemma controlled_conjTranspose {κ : Type*} [DecidableEq κ] (U : Matrix κ κ ℂ) :
    (controlled U)ᴴ = controlled (Uᴴ) := by
  ext p q
  rcases p with ⟨bp, xp⟩; rcases q with ⟨bq, xq⟩
  rw [Matrix.conjTranspose_apply]
  by_cases h : bp = bq
  · subst h
    cases bp
    · by_cases hx : xp = xq
      · subst hx; simp [controlled]
      · simp [controlled, hx, Ne.symm hx]
    · simp [controlled, Matrix.conjTranspose_apply]
  · simp [controlled, h, Ne.symm h]

private lemma kronecker_one_conjTranspose {α : Type*} [DecidableEq α] (w : ℕ)
    (U : Matrix α α ℂ) :
    (Matrix.kronecker U (1 : Matrix (Fin w) (Fin w) ℂ))ᴴ =
      Matrix.kronecker Uᴴ (1 : Matrix (Fin w) (Fin w) ℂ) := by
  ext p q
  rcases p with ⟨ap, wp⟩; rcases q with ⟨aq, wq⟩
  rw [Matrix.conjTranspose_apply, kronecker_apply', kronecker_apply',
    Matrix.conjTranspose_apply]
  by_cases hw : wp = wq
  · subst hw; simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hw, Ne.symm hw]

private def stepAdj {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I] :
    FiniteOracleStep J ctl I → FiniteOracleStep J ctl I
  | .known U => .known (star U)
  | .query k adj w l => .query k (!adj) w l
  | .controlledQuery k hk adj w l => .controlledQuery k hk (!adj) w l

private lemma stepAdj_mat {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (s : FiniteOracleStep J ctl I) :
    (stepAdj s).mat O = (s.mat O)ᴴ := by
  cases s with
  | known U =>
      change ((star U : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = (U : Matrix I I ℂ)ᴴ
      simp [Matrix.star_eq_conjTranspose]
  | query k adj w l =>
      simp only [stepAdj, FiniteOracleStep.mat, Matrix.conjTranspose_submatrix,
        kronecker_one_conjTranspose]
      cases adj <;> simp [Matrix.star_eq_conjTranspose]
  | controlledQuery k hk adj w l =>
      simp only [stepAdj, FiniteOracleStep.mat, Matrix.conjTranspose_submatrix,
        controlled_conjTranspose, kronecker_one_conjTranspose]
      cases adj <;> simp [Matrix.star_eq_conjTranspose]

private def circuitAdj {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) : FiniteOracleCircuit J ctl I :=
  c.reverse.map stepAdj

private lemma list_prod_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (l : List (Matrix I I ℂ)) :
    (l.reverse.prod)ᴴ = (l.map Matrix.conjTranspose).prod := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Matrix.conjTranspose_mul]

private lemma circuitAdj_unitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (circuitAdj c).unitary O = (c.unitary O)ᴴ := by
  unfold circuitAdj FiniteOracleCircuit.unitary
  rw [list_prod_conjTranspose, List.map_map, List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => stepAdj_mat O s

private lemma circuitAdj_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) (k : Fin r) :
    (circuitAdj c).queryCount k = c.queryCount k := by
  unfold circuitAdj FiniteOracleCircuit.queryCount
  rw [List.countP_map, List.countP_reverse]
  refine List.countP_congr ?_
  intro s _
  dsimp only [Function.comp_def]
  cases s <;> rfl

private lemma circuitAdj_steps_oracleUnitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hc : ∀ s ∈ c, stepOracleUnitary O s) :
    ∀ s ∈ circuitAdj c, stepOracleUnitary O s := by
  intro s hs
  unfold circuitAdj at hs
  rw [List.mem_map] at hs
  rcases hs with ⟨s0, hs0, rfl⟩
  rw [List.mem_reverse] at hs0
  have h0 := hc s0 hs0
  cases s0 <;> exact h0

private lemma specNorm_le_of_mulVec_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ n,
      ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)‖ ≤ C * ‖x‖) :
    specNorm A ≤ C := by
  change ‖A‖ ≤ C
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma specNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    specNorm U ≤ 1 := by
  refine specNorm_le_of_mulVec_bound U zero_le_one fun x => ?_
  change ‖act U x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact le_of_eq (act_norm_of_mem_unitaryGroup hU x)

private lemma specNorm_submatrix_two_inj_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f g : α ↪ β) (E : Matrix β β ℂ) :
    specNorm (E.submatrix f g) ≤ specNorm E := by
  refine specNorm_le_of_mulVec_bound _ (norm_nonneg E) fun x => ?_
  let xLift : EuclideanSpace ℂ β :=
    WithLp.toLp 2 fun b => ∑ a : α, if g a = b then x a else 0
  have hxLift_apply : ∀ a : α, xLift (g a) = x a := fun a => by
    change (∑ a' : α, if g a' = g a then x a' else 0) = x a
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      simp [g.injective.ne ha']
    · intro ha
      exact False.elim (ha (Finset.mem_univ _))
  have hxLift_zero : ∀ b : β, b ∉ Finset.univ.image g → xLift b = 0 := fun b hb => by
    change (∑ a : α, if g a = b then x a else 0) = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : g a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
    simp [hne]
  have hx_norm_sq : ‖xLift‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ b : β, ‖xLift b‖ ^ 2 =
        (∑ b ∈ Finset.univ.image g, ‖xLift b‖ ^ 2) +
          ∑ b ∈ Finset.univ \ Finset.univ.image g, ‖xLift b‖ ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image g))]
      exact add_comm _ _
    have hrest : ∑ b ∈ Finset.univ \ Finset.univ.image g, ‖xLift b‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_sdiff] at hb
      simp [hxLift_zero b hb.2]
    rw [hsplit, hrest, add_zero, Finset.sum_image (fun a₁ _ a₂ _ h => g.injective h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hxLift_apply a]
  have hx_norm : ‖xLift‖ = ‖x‖ := by nlinarith [norm_nonneg xLift, norm_nonneg x]
  have hmulVec : ∀ i : α,
      (E.submatrix f g *ᵥ WithLp.ofLp x) i = (E *ᵥ WithLp.ofLp xLift) (f i) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsum : ∑ b : β, E (f i) b * xLift b =
        (∑ b ∈ Finset.univ.image g, E (f i) b * xLift b) +
          ∑ b ∈ Finset.univ \ Finset.univ.image g, E (f i) b * xLift b := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image g))]
      exact add_comm _ _
    have hrest : ∑ b ∈ Finset.univ \ Finset.univ.image g, E (f i) b * xLift b = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_sdiff] at hb
      simp [hxLift_zero b hb.2]
    rw [hsum, hrest, add_zero, Finset.sum_image (fun a₁ _ a₂ _ h => g.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxLift_apply j]
  have hy_sq : ‖(WithLp.toLp 2 (E.submatrix f g *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ α)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrew : ∑ i : α, ‖(E.submatrix f g *ᵥ WithLp.ofLp x) i‖ ^ 2 =
        ∑ b ∈ Finset.univ.image f, ‖(E *ᵥ WithLp.ofLp xLift) b‖ ^ 2 := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => f.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmulVec i]
    change ∑ i : α, ‖(E.submatrix f g *ᵥ WithLp.ofLp x) i‖ ^ 2 ≤
      ∑ b : β, ‖(E *ᵥ WithLp.ofLp xLift) b‖ ^ 2
    rw [hrew]
    exact Finset.sum_le_univ_sum_of_nonneg (fun b => sq_nonneg _)
  have hy_le : ‖(WithLp.toLp 2 (E.submatrix f g *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ α)‖ ≤
      ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ := by
    by_contra hlt
    push Not at hlt
    have : ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ ^ 2 <
        ‖(WithLp.toLp 2 (E.submatrix f g *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ α)‖ ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)]
    linarith
  have hE := E.l2_opNorm_mulVec xLift
  change ‖(WithLp.toLp 2 (E *ᵥ WithLp.ofLp xLift) : EuclideanSpace ℂ β)‖ ≤ specNorm E * ‖xLift‖ at hE
  rw [hx_norm] at hE
  exact le_trans hy_le hE

/-! ### Section 2: `conjCircuit`, `liftCircuit`, `controlCircuit`, and single-slot compilation -/

private def conjStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (e : I' ≃ I) :
    FiniteOracleStep J (fun _ => true) I → FiniteOracleStep J (fun _ => true) I'
  | .known U =>
      .known ⟨(U : Matrix I I ℂ).submatrix e e, submatrix_mem_unitary e U.2⟩
  | .query k adj w layout => .query k adj w (e.trans layout)
  | .controlledQuery k hk adj w layout => .controlledQuery k hk adj w (e.trans layout)

private def conjCircuit {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (e : I' ≃ I)
    (c : FiniteOracleCircuit J (fun _ => true) I) :
    FiniteOracleCircuit J (fun _ => true) I' :=
  c.map (conjStep e)

private lemma conjCircuit_unitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J (fun _ => true) I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (conjCircuit e c).unitary O = (c.unitary O).submatrix e e := by
  induction c with
  | nil =>
      simp only [conjCircuit, List.map_nil, circuit_unitary_nil, Matrix.submatrix_one_equiv]
  | cons s cs ih =>
      simp only [conjCircuit, List.map_cons] at ih ⊢
      rw [circuit_unitary_cons, circuit_unitary_cons, ih]
      have hs : (conjStep e s).mat O = (s.mat O).submatrix e e := by
        cases s <;> rfl
      rw [hs, Matrix.submatrix_mul_equiv _ _ e e e]

private lemma conjCircuit_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J (fun _ => true) I) (k : Fin r) :
    (conjCircuit e c).queryCount k = c.queryCount k := by
  unfold conjCircuit FiniteOracleCircuit.queryCount
  rw [List.countP_map]
  refine List.countP_congr fun s _ => ?_
  cases s <;> rfl

private lemma conjCircuit_steps_oracleUnitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (c : FiniteOracleCircuit J (fun _ => true) I)
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hc : ∀ s ∈ c, stepOracleUnitary O s) :
    ∀ s ∈ conjCircuit e c, stepOracleUnitary O s := by
  intro s hs
  unfold conjCircuit at hs
  rw [List.mem_map] at hs
  rcases hs with ⟨s0, hs0, rfl⟩
  have h0 := hc s0 hs0
  cases s0 <;> exact h0

private def prodLeftComm (A B C : Type*) : A × (B × C) ≃ B × (A × C) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def liftStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I) :
    FiniteOracleStep J (fun _ => true) I → FiniteOracleStep J (fun _ => true) I'
  | .known U =>
      .known ⟨(Matrix.kronecker (1 : Matrix R R ℂ) (U : Matrix I I ℂ)).submatrix e e,
        submatrix_mem_unitary e (one_kronecker_mem_unitaryGroup U.2)⟩
  | .query k adj w layout =>
      let eProd : (Fin w × R) ≃ Fin (w * Fintype.card R) :=
        (Equiv.prodCongr (Equiv.refl (Fin w)) (Fintype.equivFin R)).trans finProdFinEquiv
      let layout' : I' ≃ J k × Fin (w * Fintype.card R) :=
        e.trans ((Equiv.prodComm R I).trans ((Equiv.prodCongr layout (Equiv.refl R)).trans
          ((Equiv.prodAssoc (J k) (Fin w) R).trans (Equiv.prodCongr (Equiv.refl (J k)) eProd))))
      .query k adj (w * Fintype.card R) layout'
  | .controlledQuery k hk adj w layout =>
      let eProd : (Fin w × R) ≃ Fin (w * Fintype.card R) :=
        (Equiv.prodCongr (Equiv.refl (Fin w)) (Fintype.equivFin R)).trans finProdFinEquiv
      let layout' : I' ≃ Bool × (J k × Fin (w * Fintype.card R)) :=
        e.trans ((Equiv.prodComm R I).trans ((Equiv.prodCongr layout (Equiv.refl R)).trans
          ((Equiv.prodAssoc Bool (J k × Fin w) R).trans
            (Equiv.prodCongr (Equiv.refl Bool)
              ((Equiv.prodAssoc (J k) (Fin w) R).trans
                (Equiv.prodCongr (Equiv.refl (J k)) eProd))))))
      .controlledQuery k hk adj (w * Fintype.card R) layout'

private def liftCircuit {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I)
    (c : FiniteOracleCircuit J (fun _ => true) I) : FiniteOracleCircuit J (fun _ => true) I' :=
  c.map (liftStep e)

private lemma liftStep_mat {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (s : FiniteOracleStep J (fun _ => true) I) :
    (liftStep e s).mat O = (Matrix.kronecker (1 : Matrix R R ℂ) (s.mat O)).submatrix e e := by
  cases s with
  | known U => rfl
  | query k adj w layout =>
      ext p q
      simp only [liftStep, FiniteOracleStep.mat, Matrix.submatrix_apply, kronecker_apply',
        Matrix.one_apply]
      set eProd : (Fin w × R) ≃ Fin (w * Fintype.card R) :=
        (Equiv.prodCongr (Equiv.refl (Fin w)) (Fintype.equivFin R)).trans finProdFinEquiv
      have hfst : ∀ x : I',
          (e.trans ((Equiv.prodComm R I).trans ((Equiv.prodCongr layout (Equiv.refl R)).trans
            ((Equiv.prodAssoc (J k) (Fin w) R).trans (Equiv.prodCongr (Equiv.refl (J k)) eProd)))) x).1 =
            (layout (e x).2).1 := fun _ => rfl
      have hsnd : ∀ x y : I',
          ((e.trans ((Equiv.prodComm R I).trans ((Equiv.prodCongr layout (Equiv.refl R)).trans
            ((Equiv.prodAssoc (J k) (Fin w) R).trans (Equiv.prodCongr (Equiv.refl (J k)) eProd)))) x).2 =
           (e.trans ((Equiv.prodComm R I).trans ((Equiv.prodCongr layout (Equiv.refl R)).trans
            ((Equiv.prodAssoc (J k) (Fin w) R).trans (Equiv.prodCongr (Equiv.refl (J k)) eProd)))) y).2) ↔
            ((layout (e x).2).2 = (layout (e y).2).2 ∧ (e x).1 = (e y).1) := fun x y => by
        change eProd ((layout (e x).2).2, (e x).1) = eProd ((layout (e y).2).2, (e y).1) ↔ _
        rw [eProd.injective.eq_iff, Prod.ext_iff]
      simp only [hfst p, hfst q, hsnd p q]
      by_cases hR : (e p).1 = (e q).1 <;> by_cases hW : (layout (e p).2).2 = (layout (e q).2).2 <;>
        simp [hR, hW]
  | controlledQuery k hk adj w layout =>
      ext p q
      simp only [liftStep, FiniteOracleStep.mat, Matrix.submatrix_apply, kronecker_apply',
        Matrix.one_apply, controlled, Matrix.of_apply]
      set eProd : (Fin w × R) ≃ Fin (w * Fintype.card R) :=
        (Equiv.prodCongr (Equiv.refl (Fin w)) (Fintype.equivFin R)).trans finProdFinEquiv
      set lay' := e.trans ((Equiv.prodComm R I).trans ((Equiv.prodCongr layout (Equiv.refl R)).trans
        ((Equiv.prodAssoc Bool (J k × Fin w) R).trans
          (Equiv.prodCongr (Equiv.refl Bool)
            ((Equiv.prodAssoc (J k) (Fin w) R).trans
              (Equiv.prodCongr (Equiv.refl (J k)) eProd))))))
      have h1 : ∀ x : I', (lay' x).1 = (layout (e x).2).1 := fun _ => rfl
      have h21 : ∀ x : I', (lay' x).2.1 = (layout (e x).2).2.1 := fun _ => rfl
      have h22 : ∀ x y : I', ((lay' x).2.2 = (lay' y).2.2) ↔
          ((layout (e x).2).2.2 = (layout (e y).2).2.2 ∧ (e x).1 = (e y).1) := fun x y => by
        change eProd ((layout (e x).2).2.2, (e x).1) = eProd ((layout (e y).2).2.2, (e y).1) ↔ _
        rw [eProd.injective.eq_iff, Prod.ext_iff]
      simp only [h1 p, h1 q, h21 p, h21 q, h22 p q]
      by_cases hb : (layout (e p).2).1 = (layout (e q).2).1
      · rw [if_pos hb, if_pos hb]
        cases hbp : (layout (e p).2).1
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply, Prod.ext_iff]
          by_cases hR : (e p).1 = (e q).1 <;>
            by_cases hJ : (layout (e p).2).2.1 = (layout (e q).2).2.1 <;>
            by_cases hW : (layout (e p).2).2.2 = (layout (e q).2).2.2 <;>
            simp [hR, hJ, hW, Prod.ext_iff, h21 p, h21 q, h22 p q]
        · simp only [↓reduceIte]
          by_cases hR : (e p).1 = (e q).1 <;>
            by_cases hW : (layout (e p).2).2.2 = (layout (e q).2).2.2 <;>
            simp [hR, hW]
      · simp [hb]

private lemma liftCircuit_unitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I)
    (c : FiniteOracleCircuit J (fun _ => true) I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (liftCircuit e c).unitary O =
      (Matrix.kronecker (1 : Matrix R R ℂ) (c.unitary O)).submatrix e e := by
  induction c with
  | nil =>
      simp only [liftCircuit, List.map_nil, circuit_unitary_nil]
      rw [kronecker_one_one, Matrix.submatrix_one_equiv]
  | cons s cs ih =>
      simp only [liftCircuit, List.map_cons] at ih ⊢
      rw [circuit_unitary_cons, circuit_unitary_cons, ih, liftStep_mat,
        Matrix.submatrix_mul_equiv _ _ e e e, kronecker_mul_kronecker, Matrix.one_mul]

private lemma liftCircuit_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I)
    (c : FiniteOracleCircuit J (fun _ => true) I) (k : Fin r) :
    (liftCircuit e c).queryCount k = c.queryCount k := by
  unfold liftCircuit FiniteOracleCircuit.queryCount
  rw [List.countP_map]
  refine List.countP_congr ?_
  intro s _
  dsimp only [Function.comp_def]
  cases s <;> rfl

private lemma liftCircuit_steps_oracleUnitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I)
    (c : FiniteOracleCircuit J (fun _ => true) I)
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hc : ∀ s ∈ c, stepOracleUnitary O s) :
    ∀ s ∈ liftCircuit e c, stepOracleUnitary O s := by
  intro s hs
  unfold liftCircuit at hs
  rw [List.mem_map] at hs
  rcases hs with ⟨s0, hs0, rfl⟩
  have h0 := hc s0 hs0
  cases s0 <;> exact h0

private def tofEquiv {I : Type*} (b : I → Bool) :
    (Bool × Bool) × I ≃ (Bool × Bool) × I where
  toFun p := ((p.1.1, xor p.1.2 (p.1.1 && b p.2)), p.2)
  invFun p := ((p.1.1, xor p.1.2 (p.1.1 && b p.2)), p.2)
  left_inv p := by rcases p with ⟨⟨c, a⟩, x⟩; simp [Bool.xor_assoc]
  right_inv p := by rcases p with ⟨⟨c, a⟩, x⟩; simp [Bool.xor_assoc]

private def controlQueryLayout {J : Type*} {I : Type*} {w : ℕ}
    (layout : I ≃ J × Fin w) : (Bool × Bool) × I ≃ Bool × (J × Fin (2 * w)) :=
  let eW : Bool × Fin w ≃ Fin (2 * w) :=
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin w))).trans finProdFinEquiv
  (Equiv.prodAssoc Bool Bool I).trans
    (Equiv.prodCongr (Equiv.refl Bool)
      ((Equiv.prodCongr (Equiv.refl Bool) layout).trans
        ((prodLeftComm Bool J (Fin w)).trans
          (Equiv.prodCongr (Equiv.refl J) eW))))

private def controlCtlLayout {J : Type*} {I : Type*} {w : ℕ}
    (layout : I ≃ Bool × (J × Fin w)) : (Bool × Bool) × I ≃ Bool × (J × Fin (4 * w)) :=
  let eW : (Bool × Bool) × Fin w ≃ Fin (4 * w) :=
    (Equiv.prodCongr ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)
      (Equiv.refl (Fin w))).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.prodComm Bool Bool) layout).trans
    ((Equiv.prodAssoc Bool Bool (Bool × (J × Fin w))).trans
      (Equiv.prodCongr (Equiv.refl Bool)
        ((Equiv.prodAssoc Bool Bool (J × Fin w)).symm.trans
          ((prodLeftComm (Bool × Bool) J (Fin w)).trans
            (Equiv.prodCongr (Equiv.refl J) eW)))))

private def controlStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I : Type} [Fintype I] [DecidableEq I] :
    FiniteOracleStep J (fun _ => true) I →
      FiniteOracleCircuit J (fun _ => true) ((Bool × Bool) × I)
  | .known U =>
      [ .known ⟨(controlled (Matrix.kronecker (1 : Matrix Bool Bool ℂ) (U : Matrix I I ℂ))).submatrix
          (Equiv.prodAssoc Bool Bool I) (Equiv.prodAssoc Bool Bool I),
          submatrix_mem_unitary (Equiv.prodAssoc Bool Bool I)
            (controlled_mem_unitary (one_kronecker_mem_unitaryGroup U.2))⟩ ]
  | .query k adj w layout =>
      [ .controlledQuery k rfl adj (2 * w) (controlQueryLayout layout) ]
  | .controlledQuery k _ adj w layout =>
      let tof := tofEquiv (fun x => (layout x).1)
      [ .known ⟨permMat tof, permMat_mem_unitaryGroup tof⟩,
        .controlledQuery k rfl adj (4 * w) (controlCtlLayout layout),
        .known ⟨permMat tof, permMat_mem_unitaryGroup tof⟩ ]

private def controlCircuit {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J (fun _ => true) I) :
    FiniteOracleCircuit J (fun _ => true) ((Bool × Bool) × I) :=
  c.flatMap controlStep

private lemma controlStep_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J (fun _ => true) I) (k : Fin r) :
    (controlStep s).queryCount k = FiniteOracleCircuit.queryCount [s] k := by
  cases s with
  | known U => rfl
  | query j adj w layout =>
      by_cases hj : j = k <;> simp [controlStep, FiniteOracleCircuit.queryCount, hj]
  | controlledQuery j hk adj w layout =>
      by_cases hj : j = k <;> simp [controlStep, FiniteOracleCircuit.queryCount, hj]

private lemma controlCircuit_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J (fun _ => true) I) (k : Fin r) :
    (controlCircuit c).queryCount k = c.queryCount k := by
  induction c with
  | nil => rfl
  | cons s cs ih =>
      simp only [controlCircuit, List.flatMap_cons] at ih ⊢
      rw [circuit_queryCount_append, ih, controlStep_queryCount]
      simp only [FiniteOracleCircuit.queryCount, List.countP_cons, List.countP_nil]
      cases s with
      | known => simp
      | query j _ _ _ => by_cases hj : j = k <;> simp [hj, Nat.add_comm]
      | controlledQuery j _ _ _ _ => by_cases hj : j = k <;> simp [hj, Nat.add_comm]

private lemma controlCircuit_steps_oracleUnitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J (fun _ => true) I)
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hc : ∀ s ∈ c, stepOracleUnitary O s) :
    ∀ s ∈ controlCircuit c, stepOracleUnitary O s := by
  intro s hs
  unfold controlCircuit at hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨s0, hs0, hs_in⟩
  have h0 := hc s0 hs0
  cases s0 with
  | known U =>
      simp only [controlStep, List.mem_singleton] at hs_in
      subst hs_in; trivial
  | query k adj w layout =>
      simp only [controlStep, List.mem_singleton] at hs_in
      subst hs_in; exact h0
  | controlledQuery k hk adj w layout =>
      simp only [controlStep, List.mem_cons, List.not_mem_nil, or_false] at hs_in
      rcases hs_in with rfl | rfl | rfl
      · trivial
      · exact h0
      · trivial

private lemma controlled_kronecker_mulVec_false {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (x : I) :
    (controlled (Matrix.kronecker (1 : Matrix Bool Bool ℂ) U)).submatrix
        (Equiv.prodAssoc Bool Bool I) (Equiv.prodAssoc Bool Bool I) *ᵥ eb ((false, false), x) =
      eb ((false, false), x) := by
  ext ⟨⟨c, a⟩, y⟩
  rw [mulVec_eb, eb_apply, Matrix.submatrix_apply, controlled, Matrix.of_apply]
  cases c <;> cases a <;> by_cases hxy : y = x <;> simp [Matrix.one_apply, hxy]

private lemma controlled_kronecker_mulVec_true {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (x : I) :
    (controlled (Matrix.kronecker (1 : Matrix Bool Bool ℂ) U)).submatrix
        (Equiv.prodAssoc Bool Bool I) (Equiv.prodAssoc Bool Bool I) *ᵥ eb ((true, false), x) =
      ∑ y : I, U y x • eb ((true, false), y) := by
  ext ⟨⟨c, a⟩, z⟩
  rw [mulVec_eb, Finset.sum_apply, Matrix.submatrix_apply, controlled, Matrix.of_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  cases c
  · simp
  · cases a
    · simp only [↓reduceIte, kronecker_apply', Matrix.one_apply, one_mul, Prod.mk.injEq,
        true_and]
      rw [Finset.sum_eq_single z]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hz; exact False.elim (hz (Finset.mem_univ _))
    · simp [kronecker_apply', Matrix.one_apply]

private lemma controlStep_mulVec_false {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (s : FiniteOracleStep J (fun _ => true) I) (x : I) :
    (controlStep s).unitary O *ᵥ eb ((false, false), x) = eb ((false, false), x) := by
  cases s with
  | known U =>
      simp only [controlStep, circuit_unitary_single]
      exact controlled_kronecker_mulVec_false (U : Matrix I I ℂ) x
  | query k adj w layout =>
      simp only [controlStep, circuit_unitary_single]
      exact controlledQuery_mulVec_eb_false O k rfl adj (2 * w) (controlQueryLayout layout) (by rfl)
  | controlledQuery k hk adj w layout =>
      have hk_mat : (FiniteOracleStep.known (allowControl := fun _ => true)
          ⟨permMat (tofEquiv (fun z => (layout z).1)),
            permMat_mem_unitaryGroup (tofEquiv (fun z => (layout z).1))⟩).mat O =
          permMat (tofEquiv (fun z => (layout z).1)) := rfl
      simp only [controlStep]
      rw [circuit_mulVec_three, hk_mat, permMat_mulVec_eb]
      have htof : tofEquiv (fun z => (layout z).1) ((false, false), x) = ((false, false), x) := by
        simp [tofEquiv]
      rw [htof, controlledQuery_mulVec_eb_false O k rfl adj (4 * w) (controlCtlLayout layout) (by rfl),
        permMat_mulVec_eb, htof]

private lemma controlStep_mulVec_true {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (s : FiniteOracleStep J (fun _ => true) I) (x : I) :
    (controlStep s).unitary O *ᵥ eb ((true, false), x) =
      ∑ y : I, s.mat O y x • eb ((true, false), y) := by
  cases s with
  | known U =>
      simp only [controlStep, circuit_unitary_single, FiniteOracleStep.mat]
      exact controlled_kronecker_mulVec_true (U : Matrix I I ℂ) x
  | query k adj w layout =>
      have hmat : (FiniteOracleStep.controlledQuery (allowControl := fun _ => true) k rfl adj
          (2 * w) (controlQueryLayout layout)).mat O =
          (controlled (Matrix.kronecker (1 : Matrix Bool Bool ℂ)
            ((FiniteOracleStep.query (allowControl := fun _ => true) k adj w layout).mat O))).submatrix
              (Equiv.prodAssoc Bool Bool I) (Equiv.prodAssoc Bool Bool I) := by
        ext ⟨⟨cp, ap⟩, xp⟩ ⟨⟨cq, aq⟩, xq⟩
        simp only [FiniteOracleStep.mat, Matrix.submatrix_apply, controlled, Matrix.of_apply,
          controlQueryLayout, Equiv.prodAssoc_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply, prodLeftComm, Equiv.coe_fn_mk, kronecker_apply',
          Matrix.one_apply]
        by_cases hc : cp = cq
        · rw [if_pos hc, if_pos hc]
          cases cp
          · simp only [Bool.false_eq_true, ↓reduceIte, Prod.ext_iff]
            have hxpq : xp = xq ↔ (layout xp).1 = (layout xq).1 ∧ (layout xp).2 = (layout xq).2 := by
              rw [← layout.injective.eq_iff, Prod.ext_iff]
            simp only [finProdFinEquiv.injective.eq_iff, Prod.ext_iff,
              finTwoEquiv.symm.injective.eq_iff, hxpq, and_left_comm]
          · simp only [↓reduceIte, finProdFinEquiv.injective.eq_iff, Prod.ext_iff,
              finTwoEquiv.symm.injective.eq_iff]
            by_cases ha : ap = aq <;> by_cases hw : (layout xp).2 = (layout xq).2 <;> simp [ha, hw]
        · simp [hc]
      simp only [controlStep, circuit_unitary_single]
      rw [hmat]
      exact controlled_kronecker_mulVec_true _ x
  | controlledQuery k hk adj w layout =>
      have hk_mat : (FiniteOracleStep.known (allowControl := fun _ => true)
          ⟨permMat (tofEquiv (fun z => (layout z).1)),
            permMat_mem_unitaryGroup (tofEquiv (fun z => (layout z).1))⟩).mat O =
          permMat (tofEquiv (fun z => (layout z).1)) := rfl
      simp only [controlStep]
      rw [circuit_mulVec_three, hk_mat, permMat_mulVec_eb]
      set tof := tofEquiv (fun z => (layout z).1)
      set lay' := controlCtlLayout layout
      by_cases hbx : (layout x).1 = true
      · have htof1 : tof ((true, false), x) = ((true, true), x) := by
          simp [tof, tofEquiv, hbx]
        rw [htof1]
        have hlay1 : (lay' ((true, true), x)).1 = true := rfl
        rw [controlledQuery_mulVec_eb_true O k rfl adj (4 * w) lay' hlay1, Matrix.mulVec_sum]
        have hsum1 : ∑ j' : J k, (permMat tof *ᵥ
            ((if adj then star (O k) else O k) j' (lay' ((true, true), x)).2.1 •
              eb (lay'.symm (true, (j', (lay' ((true, true), x)).2.2))))) =
            ∑ j' : J k, (if adj then star (O k) else O k) j' (layout x).2.1 •
              eb ((true, false), layout.symm (true, (j', (layout x).2.2))) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Matrix.mulVec_smul, permMat_mulVec_eb]
          have hsymm : lay'.symm (true, (j', (lay' ((true, true), x)).2.2)) =
              ((true, true), layout.symm (true, (j', (layout x).2.2))) := by
            apply lay'.injective
            rw [Equiv.apply_symm_apply]
            simp only [lay', controlCtlLayout, Equiv.trans_apply, Equiv.prodCongr_apply,
              Prod.map_apply, Equiv.prodComm_apply, Prod.swap, Equiv.prodAssoc_apply,
              Equiv.prodAssoc_symm_apply, Equiv.refl_apply, prodLeftComm, Equiv.coe_fn_mk,
              Equiv.apply_symm_apply, hbx]
          rw [hsymm]
          have htof2 : tof ((true, true), layout.symm (true, (j', (layout x).2.2))) =
              ((true, false), layout.symm (true, (j', (layout x).2.2))) := by
            simp [tof, tofEquiv]
          rw [htof2]
          rfl
        rw [hsum1]
        symm
        exact sum_mulVec_eb_comp (FiniteOracleStep.mat O (.controlledQuery k hk adj w layout)) x
          (fun y => ((true, false), y))
          (fun j' => layout.symm (true, (j', (layout x).2.2)))
          (fun j' => (if adj then star (O k) else O k) j' (layout x).2.1)
          (controlledQuery_mulVec_eb_true O k hk adj w layout hbx)
      · have hbf : (layout x).1 = false := Bool.eq_false_iff.mpr hbx
        have htof1 : tof ((true, false), x) = ((true, false), x) := by
          simp [tof, tofEquiv, hbf]
        rw [htof1, controlledQuery_mulVec_eb_false O k rfl adj (4 * w) lay' (by rfl),
          permMat_mulVec_eb, htof1]
        symm
        have hstep := controlledQuery_mulVec_eb_false (ctl := fun _ => true) O k hk adj w layout hbf
        calc ∑ y : I, (FiniteOracleStep.controlledQuery k hk adj w layout).mat O y x •
              eb ((true, false), y)
            = ∑ y : I, (if y = x then (1 : ℂ) else 0) • eb ((true, false), y) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                have hy := congrFun hstep y
                rw [mulVec_eb, eb_apply] at hy
                rw [hy]
          _ = eb ((true, false), x) := by
                rw [Finset.sum_eq_single x]
                · simp
                · intro y _ hy; simp [hy]
                · intro hx'; exact False.elim (hx' (Finset.mem_univ _))

private lemma controlCircuit_mulVec_false {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J (fun _ => true) I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (x : I) :
    (controlCircuit c).unitary O *ᵥ eb ((false, false), x) = eb ((false, false), x) := by
  induction c generalizing x with
  | nil => simp [controlCircuit, circuit_unitary_nil]
  | cons s cs ih =>
      simp only [controlCircuit, List.flatMap_cons, circuit_mulVec_append] at ih ⊢
      rw [controlStep_mulVec_false, ih]

private lemma controlCircuit_mulVec_true {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J (fun _ => true) I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (x : I) :
    (controlCircuit c).unitary O *ᵥ eb ((true, false), x) =
      ∑ y : I, c.unitary O y x • eb ((true, false), y) := by
  induction c generalizing x with
  | nil =>
      simp only [controlCircuit, List.flatMap_nil, circuit_unitary_nil, Matrix.one_mulVec,
        Matrix.one_apply]
      symm
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
  | cons s cs ih =>
      simp only [controlCircuit, List.flatMap_cons, circuit_mulVec_append] at ih ⊢
      rw [controlStep_mulVec_true, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, ih, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [circuit_unitary_cons, Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_smul, mul_comm]

private lemma one_kronecker_mulVec {R I : Type*} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (r : R) (x : I) :
    Matrix.kronecker (1 : Matrix R R ℂ) U *ᵥ eb (r, x) =
      ∑ y : I, U y x • eb (r, y) := by
  ext ⟨r', z⟩
  rw [mulVec_eb, Finset.sum_apply, kronecker_apply', Matrix.one_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  by_cases hr : r' = r
  · rw [if_pos hr, one_mul, Finset.sum_eq_single z]
    · simp [hr]
    · intro y _ hy; simp [hy.symm]
    · intro hz; exact False.elim (hz (Finset.mem_univ _))
  · rw [if_neg hr, zero_mul]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hr]

private def bool2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun q := (q 0, q 1)
  invFun p := ![p.1, p.2]
  left_inv q := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨b0, b1⟩; rfl

private def boolTripleEquiv : Bool × Bool × Bool ≃ Fin 8 :=
  (Equiv.prodCongr finTwoEquiv.symm
    ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finProdFinEquiv

private def e2Head (a n : ℕ) : Qubits (2 + a) × Fin n ≃ (Bool × Bool) × (Qubits a × Fin n) where
  toFun p :=
    let q := qubitsAppendEquiv 2 a p.1
    (bool2Equiv q.1, (q.2, p.2))
  invFun r := ((qubitsAppendEquiv 2 a).symm (bool2Equiv.symm r.1, r.2.1), r.2.2)
  left_inv p := by rcases p with ⟨q, i⟩; dsimp only; simp
  right_inv r := by rcases r with ⟨⟨b0, b1⟩, q, i⟩; dsimp only; simp

private lemma e2Head_zeroAnc (a n : ℕ) (i : Fin n) :
    e2Head a n (zeroAnc (2 + a), i) = ((false, false), (zeroAnc a, i)) := by
  apply Prod.ext
  · apply Prod.ext <;> rfl
  · apply Prod.ext
    · funext j; rfl
    · rfl

private def copyCtlEquiv {I S : Type*} {w_step : ℕ}
    (layout_step : I ≃ Bool × (S × Fin w_step)) :
    (Bool × Bool) × I ≃ (Bool × Bool) × I where
  toFun p := ((xor p.1.1 (layout_step p.2).1, p.1.2), p.2)
  invFun p := ((xor p.1.1 (layout_step p.2).1, p.1.2), p.2)
  left_inv p := by rcases p with ⟨⟨b0, b1⟩, x⟩; simp [Bool.xor_assoc]
  right_inv p := by rcases p with ⟨⟨b0, b1⟩, x⟩; simp [Bool.xor_assoc]

private def compileQueryEquiv {I S : Type*} {w_step : ℕ}
    (layout_step : I ≃ S × Fin w_step) :
    (Bool × Bool) × I ≃ ((Bool × Bool) × Fin w_step) × S where
  toFun p := ((p.1, (layout_step p.2).2), (layout_step p.2).1)
  invFun q := (q.1.1, layout_step.symm (q.2, q.1.2))
  left_inv p := by rcases p with ⟨bb, x⟩; simp
  right_inv q := by rcases q with ⟨⟨bb, r⟩, pm⟩; simp

private def compileCtlEquiv {I S : Type*} {w_step : ℕ}
    (layout_step : I ≃ Bool × (S × Fin w_step)) :
    (Bool × Bool) × I ≃ (Bool × Fin w_step) × ((Bool × Bool) × S) where
  toFun p :=
    let ls := layout_step p.2
    ((ls.1, ls.2.2), (p.1, ls.2.1))
  invFun q := (q.2.1, layout_step.symm (q.1.1, (q.2.2, q.1.2)))
  left_inv p := by rcases p with ⟨bb, x⟩; simp
  right_inv q := by rcases q with ⟨⟨bst, r⟩, ⟨bb, pm⟩⟩; simp

private def compileQueryStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ S × Fin w_step) :
    FiniteOracleCircuit J (fun _ => true) ((Bool × Bool) × I) :=
  let c_inner := if adj then circuitAdj c_sub else c_sub
  liftCircuit (compileQueryEquiv layout_step) c_inner

private def compileCtlQueryStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ Bool × (S × Fin w_step)) :
    FiniteOracleCircuit J (fun _ => true) ((Bool × Bool) × I) :=
  let c_inner := if adj then circuitAdj c_sub else c_sub
  let cpy := copyCtlEquiv layout_step
  [ .known ⟨permMat cpy, permMat_mem_unitaryGroup cpy⟩ ] ++
    liftCircuit (compileCtlEquiv layout_step) (controlCircuit c_inner) ++
    [ .known ⟨permMat cpy, permMat_mem_unitaryGroup cpy⟩ ]

private lemma compileQueryStep_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ S × Fin w_step) (j : Fin r) :
    (compileQueryStep c_sub adj w_step layout_step).queryCount j = c_sub.queryCount j := by
  unfold compileQueryStep
  rw [liftCircuit_queryCount]
  cases adj
  · rfl
  · exact circuitAdj_queryCount c_sub j

private lemma compileCtlQueryStep_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ Bool × (S × Fin w_step)) (j : Fin r) :
    (compileCtlQueryStep c_sub adj w_step layout_step).queryCount j = c_sub.queryCount j := by
  unfold compileCtlQueryStep
  rw [circuit_queryCount_append, circuit_queryCount_append, liftCircuit_queryCount,
    controlCircuit_queryCount]
  have h0 : FiniteOracleCircuit.queryCount
      ([FiniteOracleStep.known (allowControl := fun _ => true)
        ⟨permMat (copyCtlEquiv layout_step), permMat_mem_unitaryGroup _⟩] :
        FiniteOracleCircuit J (fun _ => true) ((Bool × Bool) × I)) j = 0 := by
    simp [FiniteOracleCircuit.queryCount]
  rw [h0, add_zero, zero_add]
  cases adj
  · rfl
  · exact circuitAdj_queryCount c_sub j

private lemma compileQueryStep_steps {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ S × Fin w_step)
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hsub : ∀ s ∈ c_sub, stepOracleUnitary O s) :
    ∀ s ∈ compileQueryStep c_sub adj w_step layout_step, stepOracleUnitary O s := by
  refine liftCircuit_steps_oracleUnitary (compileQueryEquiv layout_step) _ ?_
  cases adj
  · exact hsub
  · exact circuitAdj_steps_oracleUnitary c_sub hsub

private lemma compileCtlQueryStep_steps {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ Bool × (S × Fin w_step))
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hsub : ∀ s ∈ c_sub, stepOracleUnitary O s) :
    ∀ s ∈ compileCtlQueryStep c_sub adj w_step layout_step, stepOracleUnitary O s := by
  intro s hs
  unfold compileCtlQueryStep at hs
  simp only [List.mem_append, List.mem_singleton] at hs
  rcases hs with (rfl | hs_ctrl) | rfl
  · trivial
  · refine liftCircuit_steps_oracleUnitary (compileCtlEquiv layout_step) _ ?_ s hs_ctrl
    refine controlCircuit_steps_oracleUnitary _ ?_
    cases adj
    · exact hsub
    · exact circuitAdj_steps_oracleUnitary c_sub hsub
  · trivial

private lemma compileQueryStep_mulVec {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ S × Fin w_step) (p : I) :
    (compileQueryStep c_sub adj w_step layout_step).unitary O *ᵥ eb ((false, false), p) =
      ∑ q : I, (Matrix.kronecker (if adj then star (c_sub.unitary O) else c_sub.unitary O)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step q p •
        eb ((false, false), q) := by
  dsimp only [compileQueryStep]
  rw [liftCircuit_unitary]
  ext ⟨bb, q⟩
  rw [mulVec_eb, Finset.sum_apply, Matrix.submatrix_apply, kronecker_apply', Matrix.one_apply]
  simp only [compileQueryEquiv, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, eb_apply]
  have hinner : (if adj then circuitAdj c_sub else c_sub).unitary O =
      (if adj then star (c_sub.unitary O) else c_sub.unitary O) := by
    cases adj
    · rfl
    · exact (circuitAdj_unitary c_sub O).trans (Matrix.star_eq_conjTranspose _).symm
  rw [hinner]
  by_cases hbb : bb = (false, false)
  · subst hbb
    rw [Finset.sum_eq_single q]
    · rw [Matrix.submatrix_apply, kronecker_apply', Matrix.one_apply]
      by_cases hw : (layout_step q).2 = (layout_step p).2
      · simp [hw]
      · simp [hw]
    · intro q' _ hq'
      have hne : ((false, false), q) ≠ ((false, false), q') := fun h => hq' (congrArg Prod.snd h).symm
      simp [hne]
    · intro hq; exact False.elim (hq (Finset.mem_univ _))
  · simp [hbb]

private lemma compileCtlQueryStep_mulVec {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (c_sub : FiniteOracleCircuit J (fun _ => true) S)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (adj : Bool) (w_step : ℕ) (layout_step : I ≃ Bool × (S × Fin w_step)) (p : I) :
    (compileCtlQueryStep c_sub adj w_step layout_step).unitary O *ᵥ eb ((false, false), p) =
      ∑ q : I, (controlled (Matrix.kronecker
        (if adj then star (c_sub.unitary O) else c_sub.unitary O)
        (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step q p •
        eb ((false, false), q) := by
  dsimp only [compileCtlQueryStep]
  rw [circuit_mulVec_append, circuit_mulVec_append, circuit_unitary_single]
  dsimp only [FiniteOracleStep.mat]
  rw [permMat_mulVec_eb]
  set cpy := copyCtlEquiv layout_step
  set e_ctl := compileCtlEquiv layout_step
  set c_inner := if adj then circuitAdj c_sub else c_sub
  have hinner : c_inner.unitary O = (if adj then star (c_sub.unitary O) else c_sub.unitary O) := by
    cases adj
    · rfl
    · exact (circuitAdj_unitary c_sub O).trans (Matrix.star_eq_conjTranspose _).symm
  have hstep1 : cpy ((false, false), p) = (((layout_step p).1, false), p) := by
    simp [cpy, copyCtlEquiv]
  rw [hstep1, liftCircuit_unitary]
  have hsub_mul : ∀ (M : Matrix ((Bool × Bool) × S) ((Bool × Bool) × S) ℂ)
      (r0 : Bool × Fin w_step) (z : (Bool × Bool) × S),
      (Matrix.kronecker (1 : Matrix (Bool × Fin w_step) (Bool × Fin w_step) ℂ) M).submatrix e_ctl e_ctl *ᵥ
        eb (e_ctl.symm (r0, z)) =
      ∑ z' : (Bool × Bool) × S, M z' z • eb (e_ctl.symm (r0, z')) := by
    intro M r0 z
    ext y
    rw [mulVec_eb, Finset.sum_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      kronecker_apply', Matrix.one_apply]
    simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
    by_cases hy1 : (e_ctl y).1 = r0
    · rw [if_pos hy1, one_mul, Finset.sum_eq_single (e_ctl y).2]
      · have hy : y = e_ctl.symm (r0, (e_ctl y).2) := by
          apply e_ctl.injective; rw [Equiv.apply_symm_apply]; exact Prod.ext hy1 rfl
        simp [← hy]
      · intro z' _ hz'
        have hne : y ≠ e_ctl.symm (r0, z') := by
          intro h; apply hz'; have := congrArg (fun u => (e_ctl u).2) h; simpa using this.symm
        simp [hne]
      · intro hz'; exact False.elim (hz' (Finset.mem_univ _))
    · rw [if_neg hy1, zero_mul]
      symm
      refine Finset.sum_eq_zero fun z' _ => ?_
      have hne : y ≠ e_ctl.symm (r0, z') := by
        intro h; apply hy1; have := congrArg (fun u => (e_ctl u).1) h; simpa using this
      simp [hne]
  by_cases hbp : (layout_step p).1 = true
  · have hectl_in : (((layout_step p).1, false), p) =
        e_ctl.symm ((true, (layout_step p).2.2), ((true, false), (layout_step p).2.1)) := by
      apply e_ctl.injective
      simp [e_ctl, compileCtlEquiv, hbp]
    rw [hectl_in, hsub_mul]
    have hctrl : (∑ z' : (Bool × Bool) × S,
        (controlCircuit c_inner).unitary O z' ((true, false), (layout_step p).2.1) •
          eb (e_ctl.symm ((true, (layout_step p).2.2), z'))) =
        ∑ pM' : S, c_inner.unitary O pM' (layout_step p).2.1 •
          eb (e_ctl.symm ((true, (layout_step p).2.2), ((true, false), pM'))) :=
      sum_mulVec_eb_comp ((controlCircuit c_inner).unitary O) ((true, false), (layout_step p).2.1)
        (fun z' => e_ctl.symm ((true, (layout_step p).2.2), z'))
        (fun pM' => ((true, false), pM'))
        (fun pM' => c_inner.unitary O pM' (layout_step p).2.1)
        (controlCircuit_mulVec_true c_inner O (layout_step p).2.1)
    rw [hctrl, Matrix.mulVec_sum]
    have hsum3 : (∑ pM' : S, permMat cpy *ᵥ (c_inner.unitary O pM' (layout_step p).2.1 •
        eb (e_ctl.symm ((true, (layout_step p).2.2), ((true, false), pM'))))) =
        ∑ pM' : S, c_inner.unitary O pM' (layout_step p).2.1 •
          eb ((false, false), layout_step.symm (true, (pM', (layout_step p).2.2))) := by
      refine Finset.sum_congr rfl fun pM' _ => ?_
      rw [Matrix.mulVec_smul, permMat_mulVec_eb]
      have hlast : cpy (e_ctl.symm ((true, (layout_step p).2.2), ((true, false), pM'))) =
          ((false, false), layout_step.symm (true, (pM', (layout_step p).2.2))) := by
        simp [cpy, copyCtlEquiv, e_ctl, compileCtlEquiv]
      rw [hlast]
    rw [hsum3, hinner]
    let O_sub : (k : Fin 1) → Matrix ((fun _ : Fin 1 => S) k) ((fun _ : Fin 1 => S) k) ℂ :=
      fun _ => c_sub.unitary O
    symm
    exact sum_mulVec_eb_comp
      (FiniteOracleStep.mat (ctl := fun _ => true) O_sub
        (.controlledQuery 0 rfl adj w_step layout_step)) p
      (fun q => ((false, false), q))
      (fun pM' => layout_step.symm (true, (pM', (layout_step p).2.2)))
      (fun pM' => (if adj then star (O_sub 0) else O_sub 0) pM' (layout_step p).2.1)
      (controlledQuery_mulVec_eb_true (ctl := fun _ => true) O_sub 0 rfl adj w_step layout_step hbp)
  · have hbf : (layout_step p).1 = false := Bool.eq_false_iff.mpr hbp
    have hectl_in : (((layout_step p).1, false), p) =
        e_ctl.symm ((false, (layout_step p).2.2), ((false, false), (layout_step p).2.1)) := by
      apply e_ctl.injective
      simp [e_ctl, compileCtlEquiv, hbf]
    rw [hectl_in, hsub_mul]
    have hctrl : (∑ z' : (Bool × Bool) × S,
        (controlCircuit c_inner).unitary O z' ((false, false), (layout_step p).2.1) •
          eb (e_ctl.symm ((false, (layout_step p).2.2), z'))) =
        eb ((false, false), p) := by
      have hc_f := controlCircuit_mulVec_false c_inner O (layout_step p).2.1
      have hstep_z : ∀ z', ((controlCircuit c_inner).unitary O) z' ((false, false), (layout_step p).2.1) =
          if z' = ((false, false), (layout_step p).2.1) then 1 else 0 := fun z' => by
        have := congrFun hc_f z'
        rw [mulVec_eb, eb_apply] at this
        exact this
      simp_rw [hstep_z]
      rw [Finset.sum_eq_single ((false, false), (layout_step p).2.1)]
      · simp only [↓reduceIte, one_smul, ← hectl_in, hbf]
      · intro z' _ hz'; simp [hz']
      · intro hz'; exact False.elim (hz' (Finset.mem_univ _))
    rw [hctrl, permMat_mulVec_eb]
    have hlast : cpy ((false, false), p) = ((false, false), p) := by
      simp [cpy, copyCtlEquiv, hbf]
    rw [hlast]
    let O_sub : (k : Fin 1) → Matrix ((fun _ : Fin 1 => S) k) ((fun _ : Fin 1 => S) k) ℂ :=
      fun _ => c_sub.unitary O
    have hstep := controlledQuery_mulVec_eb_false (ctl := fun _ => true)
      O_sub 0 rfl adj w_step layout_step hbf
    symm
    calc ∑ q : I, (FiniteOracleStep.controlledQuery (J := fun _ : Fin 1 => S)
          (allowControl := fun _ => true) 0 rfl adj w_step layout_step).mat O_sub q p •
          eb ((false, false), q)
        = ∑ q : I, (if q = p then (1 : ℂ) else 0) • eb ((false, false), q) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            have hq := congrFun hstep q
            rw [mulVec_eb, eb_apply] at hq
            rw [hq]
      _ = eb ((false, false), p) := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hq; simp [hq]
            · intro hp'; exact False.elim (hp' (Finset.mem_univ _))

private def compileOverBlockStep {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {a_blk n a' : ℕ}
    (c_blk : FiniteOracleCircuit J (fun _ => true) (Qubits a_blk × Fin n)) :
    FiniteOracleStep (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n) →
      FiniteOracleCircuit J (fun _ => true) ((Bool × Bool) × (Qubits a' × Fin n))
  | .known U =>
      [ .known ⟨Matrix.kronecker (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)
          (U : Matrix (Qubits a' × Fin n) (Qubits a' × Fin n) ℂ),
          one_kronecker_mem_unitaryGroup U.2⟩ ]
  | .query _ adj _ layout_step => compileQueryStep c_blk adj _ layout_step
  | .controlledQuery _ _ adj _ layout_step => compileCtlQueryStep c_blk adj _ layout_step

private def compileOverBlock {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {a_blk n a' : ℕ}
    (c_blk : FiniteOracleCircuit J (fun _ => true) (Qubits a_blk × Fin n))
    (c_oaa : FiniteOracleCircuit (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n)) :
    FiniteOracleCircuit J (fun _ => true) (Qubits (2 + a') × Fin n) :=
  conjCircuit (e2Head a' n) (c_oaa.flatMap (compileOverBlockStep c_blk))

private lemma compileOverBlockStep_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {a_blk n a' : ℕ}
    (c_blk : FiniteOracleCircuit J (fun _ => true) (Qubits a_blk × Fin n))
    (s : FiniteOracleStep (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n)) (j : Fin r) :
    (compileOverBlockStep c_blk s).queryCount j =
      FiniteOracleCircuit.queryCount [s] (0 : Fin 1) * c_blk.queryCount j := by
  cases s with
  | known U => simp [compileOverBlockStep, FiniteOracleCircuit.queryCount]
  | query k adj w_step layout_step =>
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      dsimp only [compileOverBlockStep]
      rw [compileQueryStep_queryCount]
      simp [FiniteOracleCircuit.queryCount]
  | controlledQuery k hk adj w_step layout_step =>
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      dsimp only [compileOverBlockStep]
      rw [compileCtlQueryStep_queryCount]
      simp [FiniteOracleCircuit.queryCount]

private lemma compileOverBlock_queryCount {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {a_blk n a' : ℕ}
    (c_blk : FiniteOracleCircuit J (fun _ => true) (Qubits a_blk × Fin n))
    (c_oaa : FiniteOracleCircuit (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n))
    (j : Fin r) :
    (compileOverBlock c_blk c_oaa).queryCount j = c_oaa.queryCount 0 * c_blk.queryCount j := by
  unfold compileOverBlock
  rw [conjCircuit_queryCount]
  induction c_oaa with
  | nil => simp [FiniteOracleCircuit.queryCount]
  | cons s cs ih =>
      simp only [List.flatMap_cons]
      rw [circuit_queryCount_append, ih, compileOverBlockStep_queryCount]
      have hcons : FiniteOracleCircuit.queryCount (s :: cs) (0 : Fin 1) =
          FiniteOracleCircuit.queryCount [s] (0 : Fin 1) + FiniteOracleCircuit.queryCount cs (0 : Fin 1) := by
        simp [FiniteOracleCircuit.queryCount, List.countP_cons]; omega
      rw [hcons, Nat.add_mul]

private lemma compileOverBlock_steps {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {a_blk n a' : ℕ}
    (c_blk : FiniteOracleCircuit J (fun _ => true) (Qubits a_blk × Fin n))
    (c_oaa : FiniteOracleCircuit (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n))
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hblk : ∀ s ∈ c_blk, stepOracleUnitary O s) :
    ∀ s ∈ compileOverBlock c_blk c_oaa, stepOracleUnitary O s := by
  refine conjCircuit_steps_oracleUnitary (e2Head a' n) _ ?_
  intro s hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨s0, _, hs_in⟩
  cases s0 with
  | known U =>
      simp only [compileOverBlockStep, List.mem_singleton] at hs_in
      subst hs_in; trivial
  | query k adj w_step layout_step =>
      exact compileQueryStep_steps c_blk adj w_step layout_step hblk s hs_in
  | controlledQuery k hk adj w_step layout_step =>
      exact compileCtlQueryStep_steps c_blk adj w_step layout_step hblk s hs_in

private lemma compileOverBlock_entry_eq {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {a_blk n a' : ℕ}
    (c_blk : FiniteOracleCircuit J (fun _ => true) (Qubits a_blk × Fin n))
    (c_oaa : FiniteOracleCircuit (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n))
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (i j : Fin n) :
    (compileOverBlock c_blk c_oaa).unitary O (zeroAnc (2 + a'), i) (zeroAnc (2 + a'), j) =
      c_oaa.unitary (fun _ => c_blk.unitary O) (zeroAnc a', i) (zeroAnc a', j) := by
  have hstep : ∀ (s : FiniteOracleStep (BlockSlot a_blk n) (fun _ => true) (Qubits a' × Fin n))
      (p : Qubits a' × Fin n),
      (compileOverBlockStep c_blk s).unitary O *ᵥ eb ((false, false), p) =
        ∑ q : Qubits a' × Fin n, s.mat (fun _ => c_blk.unitary O) q p • eb ((false, false), q) := by
    intro s p
    cases s with
    | known U =>
        simp only [compileOverBlockStep, circuit_unitary_single, FiniteOracleStep.mat]
        exact one_kronecker_mulVec (U : Matrix (Qubits a' × Fin n) (Qubits a' × Fin n) ℂ) (false, false) p
    | query k adj w_step layout_step =>
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        exact compileQueryStep_mulVec c_blk O adj w_step layout_step p
    | controlledQuery k hk adj w_step layout_step =>
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        exact compileCtlQueryStep_mulVec c_blk O adj w_step layout_step p
  have hmid : ∀ p : Qubits a' × Fin n,
      FiniteOracleCircuit.unitary (c_oaa.flatMap (compileOverBlockStep c_blk)) O *ᵥ
          eb ((false, false), p) =
        ∑ q : Qubits a' × Fin n,
          c_oaa.unitary (fun _ => c_blk.unitary O) q p • eb ((false, false), q) := by
    intro p
    induction c_oaa generalizing p with
    | nil =>
        simp only [List.flatMap_nil, circuit_unitary_nil, Matrix.one_mulVec, Matrix.one_apply]
        symm
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [hq]
        · intro hp; exact False.elim (hp (Finset.mem_univ _))
    | cons s cs ih =>
        simp only [List.flatMap_cons, circuit_mulVec_append] at ih ⊢
        rw [hstep s p, Matrix.mulVec_sum]
        simp_rw [Matrix.mulVec_smul, ih, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        rw [circuit_unitary_cons, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_smul, mul_comm]
  unfold compileOverBlock
  rw [conjCircuit_unitary, Matrix.submatrix_apply, e2Head_zeroAnc, e2Head_zeroAnc,
    ← mulVec_eb (FiniteOracleCircuit.unitary (c_oaa.flatMap (compileOverBlockStep c_blk)) O),
    hmid, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  rw [Finset.sum_eq_single (zeroAnc a', i)]
  · simp
  · intro q _ hq
    have hne : ((false, false), (zeroAnc a', i)) ≠ ((false, false), q) :=
      fun h => hq (congrArg Prod.snd h).symm
    simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-! ### Section 3: Hermitian dilation `H_U` and oracle simulation -/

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

private def dilatedBlock2 {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun p q => match p.1, q.1 with
    | false, true => M₁ p.2 q.2
    | true, false => M₂ p.2 q.2
    | _, _ => 0

private def dilatedMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  (dilatedBlock2 A Aᴴ).submatrix (e2N N) (e2N N)

private lemma dilatedMat_isHermitian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (dilatedMat A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, dilatedMat, Matrix.submatrix_apply, dilatedBlock2,
    Matrix.of_apply]
  cases (e2N N x).1 <;> cases (e2N N y).1 <;> simp

private lemma dilatedBlock2_mul {N : ℕ} (M₁ M₂ L₁ L₂ : Matrix (Fin N) (Fin N) ℂ) :
    dilatedBlock2 M₁ M₂ * dilatedBlock2 L₁ L₂ =
      Matrix.of fun p q => match p.1, q.1 with
        | false, false => (M₁ * L₂) p.2 q.2
        | true, true => (M₂ * L₁) p.2 q.2
        | _, _ => 0 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  cases a <;> cases b <;> simp [dilatedBlock2, Matrix.mul_apply]

private lemma dilatedMat_unitary_props {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsUnit (dilatedMat U) ∧ (dilatedMat U)⁻¹ = dilatedMat U := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul : dilatedMat U * dilatedMat U = 1 := by
    dsimp [dilatedMat]
    rw [Matrix.submatrix_mul_equiv (dilatedBlock2 U Uᴴ) (dilatedBlock2 U Uᴴ) (e2N N) (e2N N) (e2N N),
      dilatedBlock2_mul, hUU, hUU']
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; cases (e2N N x).1 <;> simp
    · have hne : e2N N x ≠ e2N N y := fun h => hxy ((e2N N).injective h)
      cases h1 : (e2N N x).1 <;> cases h2 : (e2N N y).1
      · have hij : (e2N N x).2 ≠ (e2N N y).2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
        simp [hxy, h1, h2, hij]
      · simp [hxy, h1, h2]
      · simp [hxy, h1, h2]
      · have hij : (e2N N x).2 ≠ (e2N N y).2 := fun h => hne (Prod.ext (h1.trans h2.symm) h)
        simp [hxy, h1, h2, hij]
  have hu : IsUnit (dilatedMat U) := ⟨⟨dilatedMat U, dilatedMat U, hmul, hmul⟩, rfl⟩
  exact ⟨hu, Matrix.inv_eq_right_inv hmul⟩

private lemma dilatedMat_isSparse_N {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    IsSparse (dilatedMat A) N := by
  constructor
  · intro r
    rcases hr : e2N N r with ⟨a, _⟩
    let f : Fin N → Fin (2 * N) := fun j => (e2N N).symm (!a, j)
    have hsub : (Finset.univ.filter fun c => dilatedMat A r c ≠ 0) ⊆ Finset.univ.image f := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dilatedMat,
        Matrix.submatrix_apply, hr, dilatedBlock2, Matrix.of_apply] at hc
      rcases hcq : e2N N c with ⟨b, j⟩
      rw [hcq] at hc
      cases a <;> cases b <;> simp at hc
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨j, by simp [f, ← hcq]⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨j, by simp [f, ← hcq]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · intro c
    rcases hcq : e2N N c with ⟨b, _⟩
    let f : Fin N → Fin (2 * N) := fun i => (e2N N).symm (!b, i)
    have hsub : (Finset.univ.filter fun r => dilatedMat A r c ≠ 0) ⊆ Finset.univ.image f := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dilatedMat,
        Matrix.submatrix_apply, hcq, dilatedBlock2, Matrix.of_apply] at hr
      rcases hrp : e2N N r with ⟨a, i⟩
      rw [hrp] at hr
      cases a <;> cases b <;> simp at hr
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by simp [f, ← hrp]⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by simp [f, ← hrp]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma dilatedMat_specNorm_le_one {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    specNorm (dilatedMat U) ≤ 1 := by
  refine specNorm_le_of_mulVec_bound _ zero_le_one fun x => ?_
  have hmul : dilatedMat U * dilatedMat U = 1 := by
    have hU' := (dilatedMat_unitary_props hU).2
    have hu := (dilatedMat_unitary_props hU).1
    calc dilatedMat U * dilatedMat U
        = dilatedMat U * (dilatedMat U)⁻¹ := by rw [hU']
      _ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have h_unit : dilatedMat U ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (dilatedMat_isHermitian U).eq]
    exact hmul
  change ‖act (dilatedMat U) x‖ ≤ 1 * ‖x‖
  rw [one_mul, act_norm_of_mem_unitaryGroup h_unit x]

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

private def swapTagEquiv : Equiv.Perm (Bool × Bool) where
  toFun p := (p.1, if p.1 then p.2 else !p.2)
  invFun p := (p.1, if p.1 then p.2 else !p.2)
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private def rowPerm {N : ℕ} (hN : 0 < N) :
    Equiv.Perm (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N))) :=
  (e0Equiv hN).trans
    ((Equiv.prodCongr swapTagEquiv (Equiv.refl (Qubits (Nat.clog 2 N + Nat.clog 2 N)))).trans
      (e0Equiv hN).symm)

private def simO0 {N : ℕ} (hN : 0 < N) :
    Matrix (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)))
      (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N))) ℂ :=
  permMat (rowPerm hN)

private lemma simO0_isColumnOracle {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    IsColumnOracle (dilatedMat A).transpose N (simO0 hN) := by
  refine ⟨permMat_mem_unitaryGroup _, ?_⟩
  let ν' : Fin (2 * N) → Fin N → Fin (2 * N) := fun r l =>
    (e2N N).symm (!(e2N N r).1, l)
  refine ⟨ν', ?_, ?_, ?_⟩
  · intro r l₁ l₂ hl
    exact congrArg Prod.snd ((e2N N).symm.injective hl)
  · intro r c hrc
    simp only [Matrix.transpose_apply, dilatedMat, Matrix.submatrix_apply, dilatedBlock2,
      Matrix.of_apply] at hrc
    rcases hr : e2N N r with ⟨a, i⟩
    rcases hc : e2N N c with ⟨b, j⟩
    rw [hr, hc] at hrc
    cases a <;> cases b <;> simp at hrc
    · refine ⟨j, ?_⟩
      simp [ν', hr, ← hc]
    · refine ⟨j, ?_⟩
      simp [ν', hr, ← hc]
  · intro r l
    let lN : Fin (2 * N) := ⟨l.val, by omega⟩
    have hl_e2N : e2N N lN = (false, l) := by
      dsimp [e2N, lN]; rw [dif_pos l.isLt]
    unfold ket2
    refine act_ket_eq_of_mulVec_eb _ _ _ ?_
    rw [simO0, permMat_mulVec_eb]
    congr 1
    apply (e0Equiv hN).injective
    dsimp [rowPerm]
    rw [Equiv.apply_symm_apply]
    have hl_val : (l : ℕ) = lN.val := rfl
    rw [hl_val]
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, id_eq]
    rw [e0Equiv_append_natToBits hN r lN, e0Equiv_append_natToBits hN r (ν' r l), hl_e2N]
    have hν_e2N : e2N N (ν' r l) = (!(e2N N r).1, l) := by simp [ν']
    rw [hν_e2N]
    cases (e2N N r).1 <;> rfl

private abbrev EntryRegs (N b : ℕ) : Fin 1 → Type :=
  fun _ => Qubits (Nat.clog 2 N + Nat.clog 2 N + b)

private abbrev Reg1 (N b : ℕ) : Type :=
  Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N) + (b + 2))

private def headTail2 (b : ℕ) : Qubits (b + 2) ≃ (Bool × Bool) × Qubits b where
  toFun z := ((z 0, z 1), Fin.tail (Fin.tail z))
  invFun p := Fin.cons p.1.1 (Fin.cons p.1.2 p.2)
  left_inv z := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨b0, b1⟩, z⟩
    ext <;> simp

private lemma fin_cons2_add {b : ℕ} (a₀ a₁ c₀ c₁ : Bool) (u v : Qubits b) :
    Fin.cons (α := fun _ => Bool) a₀ (Fin.cons (α := fun _ => Bool) a₁ u) +
      Fin.cons (α := fun _ => Bool) c₀ (Fin.cons (α := fun _ => Bool) c₁ v) =
      Fin.cons (α := fun _ => Bool) (xor a₀ c₀) (Fin.cons (α := fun _ => Bool) (xor a₁ c₁) (u + v)) := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · cases a₀ <;> cases c₀ <;> rfl
  · cases a₁ <;> cases c₁ <;> rfl
  · rfl

private def decode' {b : ℕ} (decode : Qubits b → ℂ) (z : Qubits (b + 2)) : ℂ :=
  if !(z 0) then 0 else if z 1 then star (decode (Fin.tail (Fin.tail z))) else decode (Fin.tail (Fin.tail z))

private def eValEquiv (N b : ℕ) (hN : 0 < N) :
    Reg1 N b ≃ ((Bool × Bool) × (Bool × Bool)) × EntryRegs N b 0 :=
  (qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 2)).trans
    ((Equiv.prodCongr (e0Equiv hN) (headTail2 b)).trans
      ((swapPairsEquiv (Bool × Bool) _ (Bool × Bool) _).trans
        (Equiv.prodCongr (Equiv.refl _)
          (qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm)))

private lemma eValEquiv_append {N b : ℕ} (hN : 0 < N) (r c : Fin (2 * N))
    (nz cj : Bool) (z : Qubits b) :
    eValEquiv N b hN (Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons nz (Fin.cons cj z))) =
      ((((e2N N r).1, (e2N N c).1), (nz, cj)),
        Fin.append (Fin.append (natToBits (Nat.clog 2 N) (e2N N r).2.val)
          (natToBits (Nat.clog 2 N) (e2N N c).2.val)) z) := by
  simp only [eValEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  have h1 : qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 2)
      (Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons nz (Fin.cons cj z))) =
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val) (natToBits (Nat.clog 2 (2 * N)) c.val),
        Fin.cons nz (Fin.cons cj z)) :=
    (qubitsAppendEquiv (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) (b + 2)).apply_symm_apply
      (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val) (natToBits (Nat.clog 2 (2 * N)) c.val),
        Fin.cons nz (Fin.cons cj z))
  rw [h1]
  dsimp [swapPairsEquiv]
  rw [e0Equiv_append_natToBits hN r c]
  have hht : headTail2 b (Fin.cons nz (Fin.cons cj z)) = ((nz, cj), z) :=
    (headTail2 b).apply_symm_apply ((nz, cj), z)
  rw [hht]
  rfl

private def swapIJ (n b : ℕ) (rf : Bool) (v : Qubits (n + n + b)) : Qubits (n + n + b) :=
  if rf then
    let vz := qubitsAppendEquiv (n + n) b v
    let ij := qubitsAppendEquiv n n vz.1
    (qubitsAppendEquiv (n + n) b).symm ((qubitsAppendEquiv n n).symm (ij.2, ij.1), vz.2)
  else v

private lemma swapIJ_invol (n b : ℕ) (rf : Bool) (v : Qubits (n + n + b)) :
    swapIJ n b rf (swapIJ n b rf v) = v := by
  cases rf
  · rfl
  · simp [swapIJ]

private lemma swapIJ_true_append (n b : ℕ) (x y : Qubits n) (z : Qubits b) :
    swapIJ n b true (Fin.append (Fin.append x y) z) = Fin.append (Fin.append y x) z := by
  dsimp only [swapIJ, ↓reduceIte]
  have h1 : qubitsAppendEquiv (n + n) b (Fin.append (Fin.append x y) z) = (Fin.append x y, z) :=
    (qubitsAppendEquiv (n + n) b).apply_symm_apply (Fin.append x y, z)
  have h2 : qubitsAppendEquiv n n (Fin.append x y) = (x, y) :=
    (qubitsAppendEquiv n n).apply_symm_apply (x, y)
  rw [h1, h2]
  rfl

private def swapRowPerm (N b : ℕ) (hN : 0 < N) : Equiv.Perm (Reg1 N b) :=
  let inner : Equiv.Perm (((Bool × Bool) × (Bool × Bool)) × EntryRegs N b 0) :=
    { toFun := fun p => (p.1, swapIJ (Nat.clog 2 N) b p.1.1.1 p.2)
      invFun := fun p => (p.1, swapIJ (Nat.clog 2 N) b p.1.1.1 p.2)
      left_inv := fun p => Prod.ext rfl (swapIJ_invol _ _ _ _)
      right_inv := fun p => Prod.ext rfl (swapIJ_invol _ _ _ _) }
  (eValEquiv N b hN).trans (inner.trans (eValEquiv N b hN).symm)

private lemma swapRowPerm_eVal (N b : ℕ) (hN : 0 < N) (q : Reg1 N b) :
    eValEquiv N b hN (swapRowPerm N b hN q) =
      ((eValEquiv N b hN q).1, swapIJ (Nat.clog 2 N) b (eValEquiv N b hN q).1.1.1 (eValEquiv N b hN q).2) := by
  simp [swapRowPerm]

private def unprepPerm (N b : ℕ) (hN : 0 < N) : Equiv.Perm (Reg1 N b) :=
  let inner : Equiv.Perm (((Bool × Bool) × (Bool × Bool)) × EntryRegs N b 0) :=
    { toFun := fun p =>
        let rf := p.1.1.1
        let cf := p.1.1.2
        let nz := p.1.2.1
        let cj := p.1.2.2
        (((rf, cf), (xor nz (xor rf cf), xor cj (rf && !cf))), swapIJ (Nat.clog 2 N) b rf p.2)
      invFun := fun p =>
        let rf := p.1.1.1
        let cf := p.1.1.2
        let nz := p.1.2.1
        let cj := p.1.2.2
        (((rf, cf), (xor nz (xor rf cf), xor cj (rf && !cf))), swapIJ (Nat.clog 2 N) b rf p.2)
      left_inv := fun p => by
        rcases p with ⟨⟨⟨rf, cf⟩, ⟨nz, cj⟩⟩, v⟩
        dsimp
        simp [Bool.xor_assoc, swapIJ_invol]
      right_inv := fun p => by
        rcases p with ⟨⟨⟨rf, cf⟩, ⟨nz, cj⟩⟩, v⟩
        dsimp
        simp [Bool.xor_assoc, swapIJ_invol] }
  (eValEquiv N b hN).trans (inner.trans (eValEquiv N b hN).symm)

private lemma unprepPerm_eVal (N b : ℕ) (hN : 0 < N) (q : Reg1 N b) :
    eValEquiv N b hN (unprepPerm N b hN q) =
      let p := eValEquiv N b hN q
      (((p.1.1.1, p.1.1.2), (xor p.1.2.1 (xor p.1.1.1 p.1.1.2), xor p.1.2.2 (p.1.1.1 && !p.1.1.2))),
        swapIJ (Nat.clog 2 N) b p.1.1.1 p.2) := by
  simp [unprepPerm]

private def simO1Layout (N b : ℕ) (hN : 0 < N) :
    Reg1 N b ≃ Bool × (EntryRegs N b 0 × Fin 8) :=
  let inner : (((Bool × Bool) × (Bool × Bool)) × EntryRegs N b 0) ≃
      Bool × (EntryRegs N b 0 × Fin 8) :=
    { toFun := fun p => (xor p.1.1.1 p.1.1.2, (p.2, boolTripleEquiv (p.1.1.1, p.1.2.1, p.1.2.2)))
      invFun := fun q =>
        let rnc := boolTripleEquiv.symm q.2.2
        let rf := rnc.1
        let cf := xor q.1 rf
        (((rf, cf), (rnc.2.1, rnc.2.2)), q.2.1)
      left_inv := fun p => by
        rcases p with ⟨⟨⟨rf, cf⟩, ⟨nz, cj⟩⟩, v⟩
        dsimp
        simp only [Equiv.symm_apply_apply]
        cases rf <;> cases cf <;> rfl
      right_inv := fun q => by
        rcases q with ⟨x, v, f⟩
        dsimp
        rcases hft : boolTripleEquiv.symm f with ⟨rf, nz, cj⟩
        have hf : boolTripleEquiv (rf, nz, cj) = f := by
          rw [← hft, boolTripleEquiv.apply_symm_apply]
        refine Prod.ext ?_ (Prod.ext rfl hf)
        cases x <;> cases rf <;> rfl }
  (eValEquiv N b hN).trans inner

private lemma simO1Layout_fst (N b : ℕ) (hN : 0 < N) (q : Reg1 N b) :
    (simO1Layout N b hN q).1 = xor (eValEquiv N b hN q).1.1.1 (eValEquiv N b hN q).1.1.2 := rfl

private lemma simO1Layout_snd (N b : ℕ) (hN : 0 < N) (q : Reg1 N b) :
    (simO1Layout N b hN q).2 =
      ((eValEquiv N b hN q).2,
        boolTripleEquiv ((eValEquiv N b hN q).1.1.1, (eValEquiv N b hN q).1.2.1,
          (eValEquiv N b hN q).1.2.2)) := rfl

private def simO1Circuit (N b : ℕ) (hN : 0 < N) :
    FiniteOracleCircuit (EntryRegs N b) (fun _ => true) (Reg1 N b) :=
  [ .known ⟨permMat (swapRowPerm N b hN), permMat_mem_unitaryGroup _⟩,
    .controlledQuery 0 rfl false 8 (simO1Layout N b hN),
    .known ⟨permMat (unprepPerm N b hN), permMat_mem_unitaryGroup _⟩ ]

private lemma simO1Circuit_queryCount (N b : ℕ) (hN : 0 < N) :
    (simO1Circuit N b hN).queryCount 0 = 1 := by
  simp [simO1Circuit, FiniteOracleCircuit.queryCount]

private lemma simO1Circuit_steps {N b : ℕ} (hN : 0 < N)
    {O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ}
    (hO : O 0 ∈ Matrix.unitaryGroup (EntryRegs N b 0) ℂ) :
    ∀ s ∈ simO1Circuit N b hN, stepOracleUnitary O s := by
  intro s hs
  simp only [simO1Circuit, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · trivial
  · exact hO
  · trivial

private lemma simO1Circuit_isEntryOracle {N b : ℕ} (hN : 0 < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (decode : Qubits b → ℂ)
    {O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ}
    (hO : IsEntryOracle U decode (O 0)) :
    IsEntryOracle (dilatedMat U) (decode' decode) ((simO1Circuit N b hN).unitary O) := by
  rcases hO with ⟨hU0, code, hdec, hact⟩
  refine ⟨circuit_unitary_mem_unitaryGroup _ (simO1Circuit_steps hN hU0), ?_⟩
  let code' : Fin (2 * N) → Fin (2 * N) → Qubits (b + 2) := fun r c =>
    match e2N N r, e2N N c with
    | (false, i), (true, j) => Fin.cons true (Fin.cons false (code i j))
    | (true, i), (false, j) => Fin.cons true (Fin.cons true (code j i))
    | _, _ => 0
  refine ⟨code', ?_, ?_⟩
  · intro r c
    simp only [dilatedMat, Matrix.submatrix_apply, dilatedBlock2, Matrix.of_apply]
    rcases hr : e2N N r with ⟨a, i⟩
    rcases hc : e2N N c with ⟨b', j⟩
    cases a <;> cases b'
    · simp [code', hr, hc, decode']
    · simp [code', hr, hc, decode', hdec]
    · simp [code', hr, hc, decode', hdec, Matrix.conjTranspose_apply]
    · simp [code', hr, hc, decode']
  · intro r c z'
    let nz := z' 0
    let cj := z' 1
    let z := Fin.tail (Fin.tail z')
    have hz_eq : z' = Fin.cons nz (Fin.cons cj z) := by
      calc z' = Fin.cons (z' 0) (Fin.tail z') := (Fin.cons_self_tail z').symm
        _ = Fin.cons nz (Fin.cons ((Fin.tail z') 0) (Fin.tail (Fin.tail z'))) := by
            rw [Fin.cons_self_tail (Fin.tail z')]
        _ = Fin.cons nz (Fin.cons cj z) := rfl
    rw [hz_eq]
    refine act_ket_eq_of_mulVec_eb _ _ _ ?_
    dsimp only [simO1Circuit]
    rw [circuit_mulVec_three]
    have hs1 : (FiniteOracleStep.known (allowControl := fun _ => true)
        ⟨permMat (swapRowPerm N b hN), permMat_mem_unitaryGroup _⟩).mat O =
        permMat (swapRowPerm N b hN) := rfl
    have hs3 : (FiniteOracleStep.known (allowControl := fun _ => true)
        ⟨permMat (unprepPerm N b hN), permMat_mem_unitaryGroup _⟩).mat O =
        permMat (unprepPerm N b hN) := rfl
    rw [hs1, hs3, permMat_mulVec_eb]
    set q0 := Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
      (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons nz (Fin.cons cj z))
    rcases hr : e2N N r with ⟨a, i⟩
    rcases hc : e2N N c with ⟨b', j⟩
    have hval0 : eValEquiv N b hN q0 =
        (((a, b'), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
          (natToBits (Nat.clog 2 N) j.val)) z) := by
      dsimp only [q0]
      rw [eValEquiv_append hN r c nz cj z, hr, hc]
    cases a <;> cases b'
    · have hswap : swapRowPerm N b hN q0 = q0 := by
        apply (eValEquiv N b hN).injective
        rw [swapRowPerm_eVal, hval0]
        rfl
      have hlay : (simO1Layout N b hN q0).1 = false := by
        rw [simO1Layout_fst, hval0]; rfl
      rw [hswap, controlledQuery_mulVec_eb_false O 0 rfl false 8 (simO1Layout N b hN) hlay,
        permMat_mulVec_eb]
      have hunprep : unprepPerm N b hN q0 = q0 := by
        apply (eValEquiv N b hN).injective
        rw [unprepPerm_eVal, hval0]
        simp [swapIJ]
      rw [hunprep]
      have hcode : code' r c = 0 := by simp [code', hr, hc]
      rw [hcode, add_zero]
    · have hswap : swapRowPerm N b hN q0 = q0 := by
        apply (eValEquiv N b hN).injective
        rw [swapRowPerm_eVal, hval0]
        rfl
      have hlay : (simO1Layout N b hN q0).1 = true := by
        rw [simO1Layout_fst, hval0]; rfl
      rw [hswap, controlledQuery_mulVec_eb_true O 0 rfl false 8 (simO1Layout N b hN) hlay]
      have h_O_eb : O 0 *ᵥ eb (Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
          (natToBits (Nat.clog 2 N) j.val)) z) =
          eb (Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
            (natToBits (Nat.clog 2 N) j.val)) (z + code i j)) :=
        mulVec_eb_eq_of_act_ket (O 0) _ _ (hact i j z)
      let q1 := Fin.append (Fin.append (natToBits (Nat.clog 2 (2 * N)) r.val)
        (natToBits (Nat.clog 2 (2 * N)) c.val)) (Fin.cons nz (Fin.cons cj (z + code i j)))
      have hval1 : eValEquiv N b hN q1 =
          (((false, true), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
            (natToBits (Nat.clog 2 N) j.val)) (z + code i j)) := by
        dsimp only [q1]
        rw [eValEquiv_append hN r c nz cj (z + code i j), hr, hc]
      have hsum_eq : (∑ j' : EntryRegs N b 0, (if false then star (O 0) else O 0) j'
          (simO1Layout N b hN q0).2.1 •
          eb ((simO1Layout N b hN).symm (true, (j', (simO1Layout N b hN q0).2.2)))) =
          eb q1 := by
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hin : (simO1Layout N b hN q0).2.1 =
            Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) z := by
          rw [simO1Layout_snd, hval0]
        rw [hin]
        have hcol : ∀ j' : EntryRegs N b 0, O 0 j' (Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
            (natToBits (Nat.clog 2 N) j.val)) z) =
            if j' = Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
              (natToBits (Nat.clog 2 N) j.val)) (z + code i j) then 1 else 0 := fun j' => by
          have := congrFun h_O_eb j'
          rw [mulVec_eb, eb_apply] at this
          exact this
        simp_rw [hcol]
        rw [Finset.sum_eq_single (Fin.append (Fin.append (natToBits (Nat.clog 2 N) i.val)
            (natToBits (Nat.clog 2 N) j.val)) (z + code i j))]
        · simp only [↓reduceIte, one_smul]
          congr 1
          apply (simO1Layout N b hN).injective
          rw [Equiv.apply_symm_apply]
          apply Prod.ext
          · rw [simO1Layout_fst, hval1]; rfl
          · rw [simO1Layout_snd, simO1Layout_snd, hval0, hval1]
        · intro j' _ hj'; simp [hj']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum_eq, permMat_mulVec_eb]
      have hcode : code' r c = Fin.cons true (Fin.cons false (code i j)) := by
        simp [code', hr, hc]
      rw [hcode, fin_cons2_add]
      congr 1
      apply (eValEquiv N b hN).injective
      rw [unprepPerm_eVal, hval1, eValEquiv_append hN r c (xor nz true) (xor cj false) (z + code i j),
        hr, hc]
      rfl
    · let q_sw := (eValEquiv N b hN).symm
        (((true, false), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
          (natToBits (Nat.clog 2 N) i.val)) z)
      have hsw_val : eValEquiv N b hN q_sw =
          (((true, false), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
            (natToBits (Nat.clog 2 N) i.val)) z) :=
        (eValEquiv N b hN).apply_symm_apply _
      have hswap : swapRowPerm N b hN q0 = q_sw := by
        apply (eValEquiv N b hN).injective
        rw [swapRowPerm_eVal, hval0, hsw_val]
        exact Prod.ext rfl (swapIJ_true_append _ _ _ _ _)
      have hlay : (simO1Layout N b hN q_sw).1 = true := by
        rw [simO1Layout_fst, hsw_val]; rfl
      rw [hswap, controlledQuery_mulVec_eb_true O 0 rfl false 8 (simO1Layout N b hN) hlay]
      have h_O_eb : O 0 *ᵥ eb (Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
          (natToBits (Nat.clog 2 N) i.val)) z) =
          eb (Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
            (natToBits (Nat.clog 2 N) i.val)) (z + code j i)) :=
        mulVec_eb_eq_of_act_ket (O 0) _ _ (hact j i z)
      let q_sw1 := (eValEquiv N b hN).symm
        (((true, false), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
          (natToBits (Nat.clog 2 N) i.val)) (z + code j i))
      have hsw1_val : eValEquiv N b hN q_sw1 =
          (((true, false), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
            (natToBits (Nat.clog 2 N) i.val)) (z + code j i)) :=
        (eValEquiv N b hN).apply_symm_apply _
      have hsum_eq : (∑ j' : EntryRegs N b 0, (if false then star (O 0) else O 0) j'
          (simO1Layout N b hN q_sw).2.1 •
          eb ((simO1Layout N b hN).symm (true, (j', (simO1Layout N b hN q_sw).2.2)))) =
          eb q_sw1 := by
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hin : (simO1Layout N b hN q_sw).2.1 =
            Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
              (natToBits (Nat.clog 2 N) i.val)) z := by
          rw [simO1Layout_snd, hsw_val]
        rw [hin]
        have hcol : ∀ j' : EntryRegs N b 0, O 0 j' (Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
            (natToBits (Nat.clog 2 N) i.val)) z) =
            if j' = Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
              (natToBits (Nat.clog 2 N) i.val)) (z + code j i) then 1 else 0 := fun j' => by
          have := congrFun h_O_eb j'
          rw [mulVec_eb, eb_apply] at this
          exact this
        simp_rw [hcol]
        rw [Finset.sum_eq_single (Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
            (natToBits (Nat.clog 2 N) i.val)) (z + code j i))]
        · simp only [↓reduceIte, one_smul]
          congr 1
          apply (simO1Layout N b hN).injective
          rw [Equiv.apply_symm_apply]
          apply Prod.ext
          · rw [simO1Layout_fst, hsw1_val]; rfl
          · rw [simO1Layout_snd, simO1Layout_snd, hsw_val, hsw1_val]
        · intro j' _ hj'; simp [hj']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum_eq, permMat_mulVec_eb]
      have hcode : code' r c = Fin.cons true (Fin.cons true (code j i)) := by
        simp [code', hr, hc]
      rw [hcode, fin_cons2_add]
      congr 1
      apply (eValEquiv N b hN).injective
      rw [unprepPerm_eVal, hsw1_val,
        eValEquiv_append hN r c (xor nz true) (xor cj true) (z + code j i), hr, hc]
      exact Prod.ext rfl (swapIJ_true_append _ _ _ _ _)
    · let q_sw := (eValEquiv N b hN).symm
        (((true, true), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
          (natToBits (Nat.clog 2 N) i.val)) z)
      have hsw_val : eValEquiv N b hN q_sw =
          (((true, true), (nz, cj)), Fin.append (Fin.append (natToBits (Nat.clog 2 N) j.val)
            (natToBits (Nat.clog 2 N) i.val)) z) :=
        (eValEquiv N b hN).apply_symm_apply _
      have hswap : swapRowPerm N b hN q0 = q_sw := by
        apply (eValEquiv N b hN).injective
        rw [swapRowPerm_eVal, hval0, hsw_val]
        exact Prod.ext rfl (swapIJ_true_append _ _ _ _ _)
      have hlay : (simO1Layout N b hN q_sw).1 = false := by
        rw [simO1Layout_fst, hsw_val]; rfl
      rw [hswap, controlledQuery_mulVec_eb_false O 0 rfl false 8 (simO1Layout N b hN) hlay,
        permMat_mulVec_eb]
      have hunprep : unprepPerm N b hN q_sw = q0 := by
        apply (eValEquiv N b hN).injective
        rw [unprepPerm_eVal, hsw_val, hval0]
        exact Prod.ext (by simp) (swapIJ_true_append _ _ _ _ _)
      rw [hunprep]
      have hcode : code' r c = 0 := by simp [code', hr, hc]
      rw [hcode, add_zero]

private def simO {N b : ℕ} (hN : 0 < N)
    (O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ) :
    (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k)
      (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k) ℂ
  | 0 => simO0 hN
  | 1 => (simO1Circuit N b hN).unitary O
  | 2 => simO0 hN
  | 3 => (simO1Circuit N b hN).unitary O
  | 4 => 1

private lemma simO_isTwoSidedSparseAccess {N b : ℕ} (hN : 0 < N)
    (U : Matrix (Fin N) (Fin N) ℂ) (decode : Qubits b → ℂ)
    {O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ}
    (hO : IsEntryOracle U decode (O 0)) :
    LinearSystemAccess.IsTwoSidedSparseAccess (dilatedMat U) N (decode' decode)
      (simO hN O 0) (simO hN O 2) (simO hN O 1) (simO hN O 3) := by
  have hH := dilatedMat_isHermitian U
  have hcol : IsColumnOracle (dilatedMat U).transpose N (simO0 hN) :=
    simO0_isColumnOracle hN U
  have hent : IsEntryOracle (dilatedMat U) (decode' decode) ((simO1Circuit N b hN).unitary O) :=
    simO1Circuit_isEntryOracle hN U decode hO
  refine ⟨by omega, hN, by omega, hcol, hent, ?_, ?_⟩
  · simpa [simO, Matrix.IsHermitian.eq hH] using hcol
  · simpa [simO, Matrix.IsHermitian.eq hH] using hent

/-! ### Section 4: Compiling `c_14` and building the `(alpha, eta)` block encoding of `U` -/

private def simO0QueryStep {N b a_14 : ℕ} (hN : 0 < N) (adj : Bool) (w_step : ℕ)
    (layout_step : Qubits a_14 × Fin (2 * N) ≃
      Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_step) :
    FiniteOracleCircuit (EntryRegs N b) (fun _ => true)
      ((Bool × Bool) × (Qubits a_14 × Fin (2 * N))) :=
  let M : Matrix (Qubits a_14 × Fin (2 * N)) (Qubits a_14 × Fin (2 * N)) ℂ :=
    (Matrix.kronecker (if adj then star (simO0 hN) else simO0 hN)
      (1 : Matrix (Fin w_step) (Fin w_step) ℂ)).submatrix layout_step layout_step
  have hM : M ∈ Matrix.unitaryGroup (Qubits a_14 × Fin (2 * N)) ℂ := by
    have h0 : (if adj then star (simO0 hN) else simO0 hN) ∈ Matrix.unitaryGroup _ ℂ := by
      cases adj <;> simp [simO0, permMat_mem_unitaryGroup]
    exact submatrix_mem_unitary layout_step (kronecker_one_mem_unitaryGroup h0)
  [ .known ⟨Matrix.kronecker (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) M,
      one_kronecker_mem_unitaryGroup hM⟩ ]

private def simO0CtlStep {N b a_14 : ℕ} (hN : 0 < N) (adj : Bool) (w_step : ℕ)
    (layout_step : Qubits a_14 × Fin (2 * N) ≃
      Bool × (Qubits (Nat.clog 2 (2 * N) + Nat.clog 2 (2 * N)) × Fin w_step)) :
    FiniteOracleCircuit (EntryRegs N b) (fun _ => true)
      ((Bool × Bool) × (Qubits a_14 × Fin (2 * N))) :=
  let M : Matrix (Qubits a_14 × Fin (2 * N)) (Qubits a_14 × Fin (2 * N)) ℂ :=
    (controlled (Matrix.kronecker (if adj then star (simO0 hN) else simO0 hN)
      (1 : Matrix (Fin w_step) (Fin w_step) ℂ))).submatrix layout_step layout_step
  have hM : M ∈ Matrix.unitaryGroup (Qubits a_14 × Fin (2 * N)) ℂ := by
    have h0 : (if adj then star (simO0 hN) else simO0 hN) ∈ Matrix.unitaryGroup _ ℂ := by
      cases adj <;> simp [simO0, permMat_mem_unitaryGroup]
    exact submatrix_mem_unitary layout_step
      (controlled_mem_unitary (kronecker_one_mem_unitaryGroup h0))
  [ .known ⟨Matrix.kronecker (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) M,
      one_kronecker_mem_unitaryGroup hM⟩ ]

private def castQueryLayout {N b a w : ℕ} {k k' : Fin 5} (h : k = k')
    (e : Qubits a × Fin (2 * N) ≃ OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k × Fin w) :
    Qubits a × Fin (2 * N) ≃ OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k' × Fin w :=
  h ▸ e

private def castCtlQueryLayout {N b a w : ℕ} {k k' : Fin 5} (h : k = k')
    (e : Qubits a × Fin (2 * N) ≃ Bool × (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k × Fin w)) :
    Qubits a × Fin (2 * N) ≃ Bool × (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k' × Fin w) :=
  h ▸ e

private lemma castQueryLayout_self {N b a w : ℕ} {k : Fin 5} (h : k = k)
    (e : Qubits a × Fin (2 * N) ≃ OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k × Fin w) :
    castQueryLayout h e = e := rfl

private lemma castCtlQueryLayout_self {N b a w : ℕ} {k : Fin 5} (h : k = k)
    (e : Qubits a × Fin (2 * N) ≃ Bool × (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 k × Fin w)) :
    castCtlQueryLayout h e = e := rfl

private def compileSimStep {N b a_14 : ℕ} (hN : 0 < N) :
    FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)) →
    FiniteOracleCircuit (EntryRegs N b) (fun _ => true)
      ((Bool × Bool) × (Qubits a_14 × Fin (2 * N)))
  | .known U =>
      [ .known ⟨Matrix.kronecker (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)
          (U : Matrix (Qubits a_14 × Fin (2 * N)) (Qubits a_14 × Fin (2 * N)) ℂ),
          one_kronecker_mem_unitaryGroup U.2⟩ ]
  | .query k adj w_step layout_step =>
      if hk0 : k = 0 then simO0QueryStep hN adj w_step (castQueryLayout hk0 layout_step)
      else if hk1 : k = 1 then compileQueryStep (simO1Circuit N b hN) adj w_step (castQueryLayout hk1 layout_step)
      else if hk2 : k = 2 then simO0QueryStep hN adj w_step (castQueryLayout hk2 layout_step)
      else if hk3 : k = 3 then compileQueryStep (simO1Circuit N b hN) adj w_step (castQueryLayout hk3 layout_step)
      else []
  | .controlledQuery k _ adj w_step layout_step =>
      if hk0 : k = 0 then simO0CtlStep hN adj w_step (castCtlQueryLayout hk0 layout_step)
      else if hk1 : k = 1 then compileCtlQueryStep (simO1Circuit N b hN) adj w_step (castCtlQueryLayout hk1 layout_step)
      else if hk2 : k = 2 then simO0CtlStep hN adj w_step (castCtlQueryLayout hk2 layout_step)
      else if hk3 : k = 3 then compileCtlQueryStep (simO1Circuit N b hN) adj w_step (castCtlQueryLayout hk3 layout_step)
      else []

private def compileSim {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N))) :
    FiniteOracleCircuit (EntryRegs N b) (fun _ => true) (Qubits (2 + a_14) × Fin (2 * N)) :=
  conjCircuit (e2Head a_14 (2 * N)) (c_14.flatMap (compileSimStep hN))

private lemma compileSimStep_queryCount {N b a_14 : ℕ} (hN : 0 < N)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N))) :
    (compileSimStep hN s).queryCount 0 ≤
      FiniteOracleCircuit.queryCount [s] 0 + FiniteOracleCircuit.queryCount [s] 1 +
        FiniteOracleCircuit.queryCount [s] 2 + FiniteOracleCircuit.queryCount [s] 3 := by
  cases s with
  | known U => simp [compileSimStep, FiniteOracleCircuit.queryCount]
  | query k adj w_step layout_step =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileSimStep]; rw [dif_pos rfl]
        simp [simO0QueryStep, FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]; rw [dif_neg (by decide), dif_pos rfl]
        refine le_trans (le_of_eq ((compileQueryStep_queryCount (simO1Circuit N b hN) adj w_step _ 0).trans
          (simO1Circuit_queryCount N b hN))) ?_
        simp [FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]; rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl]
        simp [simO0QueryStep, FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl]
        refine le_trans (le_of_eq ((compileQueryStep_queryCount (simO1Circuit N b hN) adj w_step _ 0).trans
          (simO1Circuit_queryCount N b hN))) ?_
        simp [FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)]
        simp [FiniteOracleCircuit.queryCount]
  | controlledQuery k hk0 adj w_step layout_step =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileSimStep]; rw [dif_pos rfl]
        simp [simO0CtlStep, FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]; rw [dif_neg (by decide), dif_pos rfl]
        refine le_trans (le_of_eq ((compileCtlQueryStep_queryCount (simO1Circuit N b hN) adj w_step _ 0).trans
          (simO1Circuit_queryCount N b hN))) ?_
        simp [FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]; rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl]
        simp [simO0CtlStep, FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl]
        refine le_trans (le_of_eq ((compileCtlQueryStep_queryCount (simO1Circuit N b hN) adj w_step _ 0).trans
          (simO1Circuit_queryCount N b hN))) ?_
        simp [FiniteOracleCircuit.queryCount]
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)]
        simp [FiniteOracleCircuit.queryCount]

private lemma compileSim_queryCount_le {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N))) :
    (compileSim hN c_14).queryCount 0 ≤ matrixQueries c_14 := by
  unfold compileSim matrixQueries
  rw [conjCircuit_queryCount]
  induction c_14 with
  | nil => simp [FiniteOracleCircuit.queryCount]
  | cons s cs ih =>
      simp only [List.flatMap_cons]
      rw [circuit_queryCount_append]
      have hs := compileSimStep_queryCount hN s
      have hcons : ∀ j : Fin 5, FiniteOracleCircuit.queryCount (s :: cs) j =
          FiniteOracleCircuit.queryCount [s] j + FiniteOracleCircuit.queryCount cs j := by
        intro j
        simp [FiniteOracleCircuit.queryCount, List.countP_cons]; omega
      rw [hcons 0, hcons 1, hcons 2, hcons 3]
      omega

private lemma compileSim_steps {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    {O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ}
    (hO : O 0 ∈ Matrix.unitaryGroup (EntryRegs N b 0) ℂ) :
    ∀ s ∈ compileSim hN c_14, stepOracleUnitary O s := by
  refine conjCircuit_steps_oracleUnitary (e2Head a_14 (2 * N)) _ ?_
  intro s hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨s0, _, hs_in⟩
  cases s0 with
  | known U =>
      simp only [compileSimStep, List.mem_singleton] at hs_in
      subst hs_in; trivial
  | query k adj w_step layout_step =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileSimStep] at hs_in
        rw [dif_pos rfl] at hs_in
        simp only [simO0QueryStep, List.mem_singleton] at hs_in
        subst hs_in; trivial
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_pos rfl] at hs_in
        exact compileQueryStep_steps (simO1Circuit N b hN) adj w_step _
          (simO1Circuit_steps hN hO) s hs_in
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl] at hs_in
        simp only [simO0QueryStep, List.mem_singleton] at hs_in
        subst hs_in; trivial
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl] at hs_in
        exact compileQueryStep_steps (simO1Circuit N b hN) adj w_step _
          (simO1Circuit_steps hN hO) s hs_in
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)] at hs_in
        simp at hs_in
  | controlledQuery k hk0 adj w_step layout_step =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileSimStep] at hs_in
        rw [dif_pos rfl] at hs_in
        simp only [simO0CtlStep, List.mem_singleton] at hs_in
        subst hs_in; trivial
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_pos rfl] at hs_in
        exact compileCtlQueryStep_steps (simO1Circuit N b hN) adj w_step _
          (simO1Circuit_steps hN hO) s hs_in
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl] at hs_in
        simp only [simO0CtlStep, List.mem_singleton] at hs_in
        subst hs_in; trivial
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl] at hs_in
        exact compileCtlQueryStep_steps (simO1Circuit N b hN) adj w_step _
          (simO1Circuit_steps hN hO) s hs_in
      · dsimp only [compileSimStep] at hs_in
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)] at hs_in
        simp at hs_in

private lemma compileSimStep_mulVec {N b a_14 : ℕ} (hN : 0 < N)
    (O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0)
      (fun _ => true) (Qubits a_14 × Fin (2 * N)))
    (p : Qubits a_14 × Fin (2 * N)) :
    (compileSimStep hN s).unitary O *ᵥ eb ((false, false), p) =
      ∑ q : Qubits a_14 × Fin (2 * N), s.mat (simO hN O) q p • eb ((false, false), q) := by
  cases s with
  | known U =>
      simp only [compileSimStep, circuit_unitary_single, FiniteOracleStep.mat]
      exact one_kronecker_mulVec (U : Matrix (Qubits a_14 × Fin (2 * N)) _ ℂ) (false, false) p
  | query k adj w_step layout_step =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileSimStep]
        rw [dif_pos rfl, castQueryLayout_self]
        simp only [simO0QueryStep, circuit_unitary_single, FiniteOracleStep.mat, simO]
        exact one_kronecker_mulVec _ (false, false) p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_pos rfl, castQueryLayout_self]
        exact compileQueryStep_mulVec (simO1Circuit N b hN) O adj w_step layout_step p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl, castQueryLayout_self]
        simp only [simO0QueryStep, circuit_unitary_single, FiniteOracleStep.mat, simO]
        exact one_kronecker_mulVec _ (false, false) p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl,
          castQueryLayout_self]
        exact compileQueryStep_mulVec (simO1Circuit N b hN) O adj w_step layout_step p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)]
        simp only [circuit_unitary_nil, Matrix.one_mulVec, FiniteOracleStep.mat, simO, star_one,
          ite_self, kronecker_one_one, Matrix.submatrix_one_equiv, Matrix.one_apply]
        symm
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [hq]
        · intro hp; exact False.elim (hp (Finset.mem_univ _))
  | controlledQuery k hk0 adj w_step layout_step =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · dsimp only [compileSimStep]
        rw [dif_pos rfl, castCtlQueryLayout_self]
        simp only [simO0CtlStep, circuit_unitary_single, FiniteOracleStep.mat, simO]
        exact one_kronecker_mulVec _ (false, false) p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_pos rfl, castCtlQueryLayout_self]
        exact compileCtlQueryStep_mulVec (simO1Circuit N b hN) O adj w_step layout_step p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_pos rfl, castCtlQueryLayout_self]
        simp only [simO0CtlStep, circuit_unitary_single, FiniteOracleStep.mat, simO]
        exact one_kronecker_mulVec _ (false, false) p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos rfl,
          castCtlQueryLayout_self]
        exact compileCtlQueryStep_mulVec (simO1Circuit N b hN) O adj w_step layout_step p
      · dsimp only [compileSimStep]
        rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide)]
        let R4 := OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0 4
        have hctrl1 : controlled (Matrix.kronecker
            (if adj then star (1 : Matrix R4 R4 ℂ) else (1 : Matrix R4 R4 ℂ))
            (1 : Matrix (Fin w_step) (Fin w_step) ℂ)) = 1 := by
          have h1 : (if adj then star (1 : Matrix R4 R4 ℂ) else (1 : Matrix R4 R4 ℂ)) = 1 := by
            cases adj <;> simp
          rw [h1, kronecker_one_one]
          ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
          cases b₁ <;> cases b₂ <;> by_cases hx : x₁ = x₂ <;>
            simp [controlled, Matrix.one_apply, hx]
        simp only [circuit_unitary_nil, Matrix.one_mulVec, FiniteOracleStep.mat, simO]
        rw [hctrl1, Matrix.submatrix_one_equiv]
        symm
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [hq]
        · intro hp; exact False.elim (hp (Finset.mem_univ _))

private lemma compileSim_flatMap_mulVec {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ)
    (p : Qubits a_14 × Fin (2 * N)) :
    FiniteOracleCircuit.unitary (c_14.flatMap (compileSimStep hN)) O *ᵥ eb ((false, false), p) =
      ∑ q : Qubits a_14 × Fin (2 * N), c_14.unitary (simO hN O) q p • eb ((false, false), q) := by
  induction c_14 generalizing p with
  | nil =>
      simp only [List.flatMap_nil, circuit_unitary_nil, Matrix.one_mulVec, Matrix.one_apply]
      symm
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq; simp [hq]
      · intro hp; exact False.elim (hp (Finset.mem_univ _))
  | cons s cs ih =>
      simp only [List.flatMap_cons, circuit_mulVec_append] at ih ⊢
      rw [compileSimStep_mulVec hN O s p, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, ih, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r0 _ => ?_
      rw [circuit_unitary_cons, Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul]
      congr 1
      exact mul_comm _ _

private lemma compileSim_entry_eq {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ) (r c : Fin (2 * N)) :
    (compileSim hN c_14).unitary O (zeroAnc (2 + a_14), r) (zeroAnc (2 + a_14), c) =
      c_14.unitary (simO hN O) (zeroAnc a_14, r) (zeroAnc a_14, c) := by
  unfold compileSim
  rw [conjCircuit_unitary, Matrix.submatrix_apply, e2Head_zeroAnc, e2Head_zeroAnc,
    ← mulVec_eb (FiniteOracleCircuit.unitary (c_14.flatMap (compileSimStep hN)) O),
    compileSim_flatMap_mulVec hN c_14 O (zeroAnc a_14, c), Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  rw [Finset.sum_eq_single (zeroAnc a_14, r)]
  · simp
  · intro q _ hq
    have hne : ((false, false), (zeroAnc a_14, r)) ≠ ((false, false), q) :=
      fun h => hq (congrArg Prod.snd h).symm
    simp [hne]
  · intro hr; exact False.elim (hr (Finset.mem_univ _))

private def headTailEquiv (a n : ℕ) :
    Qubits (a + 1) × Fin n ≃ Bool × (Qubits a × Fin n) where
  toFun p := (p.1 0, (Fin.tail p.1, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  left_inv p := Prod.ext (Fin.cons_self_tail p.1) rfl
  right_inv q := by
    rcases q with ⟨b, z, i⟩
    dsimp
    rw [Fin.cons_zero, Fin.tail_cons]

private lemma headTailEquiv_zeroAnc (a n : ℕ) (i : Fin n) :
    headTailEquiv a n (zeroAnc (a + 1), i) = (false, (zeroAnc a, i)) :=
  Prod.ext rfl (Prod.ext (by funext j; rfl) rfl)

private def headSwapEquiv (N a : ℕ) :
    Qubits (a + 1) × Fin N ≃ Qubits a × Fin (2 * N) :=
  (headTailEquiv a N).trans
    { toFun := fun q => (q.2.1, (e2N N).symm (q.1, q.2.2))
      invFun := fun r => ((e2N N r.2).1, (r.1, (e2N N r.2).2))
      left_inv := fun q => by rcases q with ⟨b, z, i⟩; simp
      right_inv := fun r => by rcases r with ⟨z, x⟩; simp }

private def xTopPerm (a N : ℕ) : Equiv.Perm (Qubits (a + 1) × Fin N) :=
  let flip : Equiv.Perm (Bool × (Qubits a × Fin N)) :=
    { toFun := fun q => (!q.1, q.2)
      invFun := fun q => (!q.1, q.2)
      left_inv := fun q => by rcases q with ⟨b, z, i⟩; simp
      right_inv := fun q => by rcases q with ⟨b, z, i⟩; simp }
  (headTailEquiv a N).trans (flip.trans (headTailEquiv a N).symm)

private def diluteMat (s : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool =>
    match a, b with
    | false, false => (s : ℂ)
    | false, true => -((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ)
    | true, false => ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ)
    | true, true => (s : ℂ)

private lemma diluteMat_mem_unitary {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diluteMat s ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  ext a b
  cases a <;> cases b <;>
    simp [diluteMat, Matrix.mul_apply, Matrix.star_apply, Complex.conj_ofReal]
  · norm_cast; nlinarith [hsq]
  · ring
  · ring
  · norm_cast; nlinarith [hsq]

private def diluteGate (a n : ℕ) (s : ℝ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  (Matrix.kronecker (diluteMat s) (1 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)).submatrix
    (headTailEquiv a n) (headTailEquiv a n)

private lemma diluteGate_mem_unitary (a n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diluteGate a n s ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ :=
  submatrix_mem_unitary (headTailEquiv a n)
    (Matrix.kronecker_mem_unitary (diluteMat_mem_unitary hs0 hs1) (one_mem _))

private def makeBlockCircuit {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    FiniteOracleCircuit (EntryRegs N b) (fun _ => true) (Qubits ((2 + a_14) + 1 + 1) × Fin N) :=
  let a_dil := 2 + a_14
  let c_dil := compileSim hN c_14
  let c_sub : FiniteOracleCircuit (EntryRegs N b) (fun _ => true) (Qubits (a_dil + 1) × Fin N) :=
    [ .known ⟨permMat (xTopPerm a_dil N), permMat_mem_unitaryGroup _⟩ ] ++
      conjCircuit (headSwapEquiv N a_dil) c_dil
  liftCircuit (headTailEquiv (a_dil + 1) N) c_sub ++
    [ .known ⟨diluteGate (a_dil + 1) N s, diluteGate_mem_unitary (a_dil + 1) N hs0 hs1⟩ ]

private lemma makeBlockCircuit_queryCount {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (makeBlockCircuit hN c_14 s hs0 hs1).queryCount 0 ≤ matrixQueries c_14 := by
  unfold makeBlockCircuit
  rw [circuit_queryCount_append, liftCircuit_queryCount, circuit_queryCount_append,
    conjCircuit_queryCount]
  have hk1 : FiniteOracleCircuit.queryCount
      ([FiniteOracleStep.known (allowControl := fun _ => true)
        ⟨permMat (xTopPerm (2 + a_14) N), permMat_mem_unitaryGroup _⟩] :
        FiniteOracleCircuit (EntryRegs N b) (fun _ => true)
          (Qubits (2 + a_14 + 1) × Fin N)) 0 = 0 := by
    simp [FiniteOracleCircuit.queryCount]
  have hk2 : FiniteOracleCircuit.queryCount
      ([FiniteOracleStep.known (allowControl := fun _ => true)
        ⟨diluteGate (2 + a_14 + 1) N s, diluteGate_mem_unitary (2 + a_14 + 1) N hs0 hs1⟩] :
        FiniteOracleCircuit (EntryRegs N b) (fun _ => true)
          (Qubits (2 + a_14 + 1 + 1) × Fin N)) 0 = 0 := by
    simp [FiniteOracleCircuit.queryCount]
  rw [hk1, hk2, zero_add, add_zero]
  exact compileSim_queryCount_le hN c_14

private lemma makeBlockCircuit_steps {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ}
    (hO : O 0 ∈ Matrix.unitaryGroup (EntryRegs N b 0) ℂ) :
    ∀ st ∈ makeBlockCircuit hN c_14 s hs0 hs1, stepOracleUnitary O st := by
  intro st hst
  unfold makeBlockCircuit at hst
  rw [List.mem_append] at hst
  rcases hst with hleft | hright
  · refine liftCircuit_steps_oracleUnitary (headTailEquiv (2 + a_14 + 1) N) _ ?_ st hleft
    intro st2 hst2
    rw [List.mem_append] at hst2
    rcases hst2 with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; trivial
    · exact conjCircuit_steps_oracleUnitary (headSwapEquiv N (2 + a_14)) _
        (compileSim_steps hN c_14 hO) st2 h2
  · simp only [List.mem_singleton] at hright; subst hright; trivial

private lemma makeBlockCircuit_entry_eq {N b a_14 : ℕ} (hN : 0 < N)
    (c_14 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters (2 * N) (b + 2) 0) (fun _ => true)
      (Qubits a_14 × Fin (2 * N)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (O : (k : Fin 1) → Matrix (EntryRegs N b k) (EntryRegs N b k) ℂ) (i j : Fin N) :
    (makeBlockCircuit hN c_14 s hs0 hs1).unitary O
        (zeroAnc (2 + a_14 + 1 + 1), i) (zeroAnc (2 + a_14 + 1 + 1), j) =
      (s : ℂ) * c_14.unitary (simO hN O)
        (zeroAnc a_14, (e2N N).symm (false, i)) (zeroAnc a_14, (e2N N).symm (true, j)) := by
  let a_dil := 2 + a_14
  let c_dil := compileSim hN c_14
  let c_sub : FiniteOracleCircuit (EntryRegs N b) (fun _ => true) (Qubits (a_dil + 1) × Fin N) :=
    [ .known ⟨permMat (xTopPerm a_dil N), permMat_mem_unitaryGroup _⟩ ] ++
      conjCircuit (headSwapEquiv N a_dil) c_dil
  have hsub_entry : c_sub.unitary O (zeroAnc (a_dil + 1), i) (zeroAnc (a_dil + 1), j) =
      c_dil.unitary O (zeroAnc a_dil, (e2N N).symm (false, i))
        (zeroAnc a_dil, (e2N N).symm (true, j)) := by
    dsimp only [c_sub]
    rw [circuit_unitary_append, conjCircuit_unitary, circuit_unitary_single]
    dsimp only [FiniteOracleStep.mat]
    rw [Matrix.mul_apply]
    have hperm : ∀ x : Qubits (a_dil + 1) × Fin N,
        permMat (xTopPerm a_dil N) x (zeroAnc (a_dil + 1), j) =
          if x = (Fin.cons true (zeroAnc a_dil), j) then 1 else 0 := fun x => by
      simp only [permMat, Matrix.of_apply]
      have hxt : xTopPerm a_dil N (zeroAnc (a_dil + 1), j) = (Fin.cons true (zeroAnc a_dil), j) := by
        apply (headTailEquiv a_dil N).injective
        have hza1 : zeroAnc (a_dil + 1) 0 = false := rfl
        have hza2 : Fin.tail (zeroAnc (a_dil + 1)) = zeroAnc a_dil := by funext _; rfl
        simp [xTopPerm, headTailEquiv, hza1, hza2]
      rw [hxt]
    simp_rw [hperm]
    rw [Finset.sum_eq_single (Fin.cons true (zeroAnc a_dil), j)]
    · simp only [↓reduceIte, mul_one, Matrix.submatrix_apply]
      have h1 : headSwapEquiv N a_dil (zeroAnc (a_dil + 1), i) =
          (zeroAnc a_dil, (e2N N).symm (false, i)) := by
        dsimp [headSwapEquiv]
        rw [headTailEquiv_zeroAnc]
      have h2 : headSwapEquiv N a_dil (Fin.cons true (zeroAnc a_dil), j) =
          (zeroAnc a_dil, (e2N N).symm (true, j)) := by
        dsimp [headSwapEquiv, headTailEquiv]
        simp
      rw [h1, h2]
    · intro x _ hx; simp [hx]
    · intro hx; exact False.elim (hx (Finset.mem_univ _))
  have hdil_mul : (makeBlockCircuit hN c_14 s hs0 hs1).unitary O =
      diluteGate (a_dil + 1) N s *
        (Matrix.kronecker (1 : Matrix Bool Bool ℂ) (c_sub.unitary O)).submatrix
          (headTailEquiv (a_dil + 1) N) (headTailEquiv (a_dil + 1) N) := by
    unfold makeBlockCircuit
    rw [circuit_unitary_append, circuit_unitary_single, liftCircuit_unitary]
    rfl
  rw [hdil_mul]
  change (diluteGate (a_dil + 1) N s *
      (Matrix.kronecker (1 : Matrix Bool Bool ℂ) (c_sub.unitary O)).submatrix
        (headTailEquiv (a_dil + 1) N) (headTailEquiv (a_dil + 1) N))
      (zeroAnc (a_dil + 1 + 1), i) (zeroAnc (a_dil + 1 + 1), j) = _
  dsimp only [diluteGate]
  rw [Matrix.submatrix_mul_equiv _ _ (headTailEquiv (a_dil + 1) N)
      (headTailEquiv (a_dil + 1) N) (headTailEquiv (a_dil + 1) N),
    kronecker_mul_kronecker, Matrix.mul_one, Matrix.one_mul, Matrix.submatrix_apply,
    headTailEquiv_zeroAnc, headTailEquiv_zeroAnc, kronecker_apply']
  change diluteMat s false false * c_sub.unitary O (zeroAnc (a_dil + 1), i) (zeroAnc (a_dil + 1), j) = _
  rw [hsub_entry, compileSim_entry_eq]
  rfl

/-! ### Section 5: Block-encoding error to state error -/

private lemma norm_tensorVec_zeroKet {a N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    ‖tensorVec (zeroKet a) v‖ = ‖v‖ := by
  have hsq : ‖tensorVec (zeroKet a) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin a => false)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [tensorVec, zeroKet, ket, PiLp.single_apply]
    · intro z _ hz
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [tensorVec, zeroKet, ket, PiLp.single_apply, hz]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  nlinarith [norm_nonneg (tensorVec (zeroKet a) v), norm_nonneg v]

private lemma inner_tensorVec_zeroKet {a N : ℕ}
    (u v : EuclideanSpace ℂ (Fin N)) :
    @inner ℂ (EuclideanSpace ℂ (Qubits a × Fin N)) _
      (tensorVec (zeroKet a) u) (tensorVec (zeroKet a) v) =
      @inner ℂ (EuclideanSpace ℂ (Fin N)) _ u v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin a => false)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [tensorVec, zeroKet, ket, PiLp.single_apply]
  · intro z _ hz
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [tensorVec, zeroKet, ket, PiLp.single_apply, hz]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma inner_tensorVec_zeroKet_act {a N : ℕ}
    (W : Matrix (Qubits a × Fin N) (Qubits a × Fin N) ℂ)
    (u ψ : EuclideanSpace ℂ (Fin N)) :
    @inner ℂ (EuclideanSpace ℂ (Qubits a × Fin N)) _
      (tensorVec (zeroKet a) u) (act W (tensorVec (zeroKet a) ψ)) =
      @inner ℂ (EuclideanSpace ℂ (Fin N)) _ u
        (act (Matrix.of fun i j => W (zeroAnc a, i) (zeroAnc a, j)) ψ) := by
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => W (zeroAnc a, i) (zeroAnc a, j)
  have hza : zeroAnc a = (fun _ : Fin a => false) := funext fun _ => rfl
  have hact_zero : ∀ i : Fin N,
      (act W (tensorVec (zeroKet a) ψ)) (zeroAnc a, i) = (act B ψ) i := fun i => by
    change (W *ᵥ WithLp.ofLp (tensorVec (zeroKet a) ψ)) (zeroAnc a, i) =
      (B *ᵥ WithLp.ofLp ψ) i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin a => false)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [B, tensorVec, zeroKet, ket, hza, PiLp.single_apply]
    · intro z _ hz
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [tensorVec, zeroKet, ket, PiLp.single_apply, hz]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hleft_zero : ∀ i : Fin N, (tensorVec (zeroKet a) u) (zeroAnc a, i) = u i := fun i => by
    simp [tensorVec, zeroKet, ket, hza, PiLp.single_apply]
  have hleft_ne : ∀ z : Qubits a, z ≠ (fun _ => false) → ∀ i : Fin N,
      (tensorVec (zeroKet a) u) (z, i) = 0 := fun z hz i => by
    simp [tensorVec, zeroKet, ket, PiLp.single_apply, hz]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin a => false)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (act W (tensorVec (zeroKet a) ψ)) (zeroAnc a, i) *
        star ((tensorVec (zeroKet a) u) (zeroAnc a, i)) =
      (act B ψ) i * star (u i)
    rw [hact_zero i, hleft_zero i]
  · intro z _ hz
    refine Finset.sum_eq_zero fun i _ => ?_
    change (act W (tensorVec (zeroKet a) ψ)) (z, i) *
        star ((tensorVec (zeroKet a) u) (z, i)) = 0
    rw [hleft_ne z hz i, star_zero, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma blockEncoding_state_error {a N : ℕ}
    {W : Matrix (Qubits a × Fin N) (Qubits a × Fin N) ℂ}
    {U : Matrix (Fin N) (Fin N) ℂ} {δ eps : ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hBE : IsBlockEncoding (zeroAnc a) W 1 δ U)
    (heps : 0 ≤ eps) (hδ : 2 * δ ≤ eps ^ 2)
    (ψ : EuclideanSpace ℂ (Fin N)) (hψ : IsState ψ) :
    ‖act W (tensorVec (zeroKet a) ψ) - tensorVec (zeroKet a) (act U ψ)‖ ≤ eps := by
  rcases hBE with ⟨hW, hBerr⟩
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => W (zeroAnc a, i) (zeroAnc a, j)
  have hB_norm : specNorm (B - U) ≤ δ := by
    simpa [B, Complex.ofReal_one, one_smul] using hBerr
  let φ : EuclideanSpace ℂ (Qubits a × Fin N) := act W (tensorVec (zeroKet a) ψ)
  let χ : EuclideanSpace ℂ (Qubits a × Fin N) := tensorVec (zeroKet a) (act U ψ)
  have hψ_norm : ‖ψ‖ = 1 := hψ
  have hφ_norm : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [act_norm_of_mem_unitaryGroup hW, norm_tensorVec_zeroKet, hψ_norm]
  have hUψ_norm : ‖act U ψ‖ = 1 := by
    rw [act_norm_of_mem_unitaryGroup hU, hψ_norm]
  have hχ_norm : ‖χ‖ = 1 := by
    dsimp only [χ]
    rw [norm_tensorVec_zeroKet, hUψ_norm]
  have hB_sub : act B ψ = act U ψ + act (B - U) ψ := by
    ext i
    simp [act, Matrix.sub_mulVec]
  have hinner_eq : @inner ℂ _ _ χ φ = 1 + @inner ℂ _ _ (act U ψ) (act (B - U) ψ) := by
    dsimp only [χ, φ]
    rw [inner_tensorVec_zeroKet_act W (act U ψ) ψ, hB_sub, inner_add_right]
    have hself : @inner ℂ (EuclideanSpace ℂ (Fin N)) _ (act U ψ) (act U ψ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hUψ_norm]
      norm_num
    rw [hself]
  have hcs : ‖@inner ℂ _ _ (act U ψ) (act (B - U) ψ)‖ ≤ δ := by
    refine le_trans (norm_inner_le_norm (act U ψ) (act (B - U) ψ)) ?_
    rw [hUψ_norm, one_mul]
    have hop := (B - U).l2_opNorm_mulVec ψ
    change ‖act (B - U) ψ‖ ≤ specNorm (B - U) * ‖ψ‖ at hop
    rw [hψ_norm, mul_one] at hop
    exact le_trans hop hB_norm
  have hre_ge : 1 - δ ≤ (@inner ℂ _ _ χ φ).re := by
    have hre1 : (@inner ℂ _ _ (act U ψ) (act (B - U) ψ)).re ≥ -δ := by
      have habs : |(@inner ℂ _ _ (act U ψ) (act (B - U) ψ)).re| ≤ δ :=
        le_trans (Complex.abs_re_le_norm _) hcs
      linarith [neg_abs_le ((@inner ℂ _ _ (act U ψ) (act (B - U) ψ)).re)]
    rw [hinner_eq, Complex.add_re, Complex.one_re]
    linarith
  have hnorm_sq : ‖φ - χ‖ ^ 2 = ‖φ‖ ^ 2 + ‖χ‖ ^ 2 - 2 * (@inner ℂ _ _ χ φ).re := by
    have h1 : ((‖φ - χ‖ ^ 2 : ℝ) : ℂ) = @inner ℂ _ _ (φ - χ) (φ - χ) := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (φ - χ)).symm
    have h2 : @inner ℂ _ _ (φ - χ) (φ - χ) =
        @inner ℂ _ _ φ φ - @inner ℂ _ _ φ χ - @inner ℂ _ _ χ φ + @inner ℂ _ _ χ χ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h3 : (@inner ℂ _ _ φ χ).re = (@inner ℂ _ _ χ φ).re := by
      rw [← inner_conj_symm χ φ, Complex.conj_re]
    have h4 : ‖φ - χ‖ ^ 2 =
        (@inner ℂ _ _ φ φ - @inner ℂ _ _ φ χ - @inner ℂ _ _ χ φ + @inner ℂ _ _ χ χ).re := by
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re, h2] at hre
      exact hre
    have hself_re : ∀ v : EuclideanSpace ℂ (Qubits a × Fin N),
        (@inner ℂ _ _ v v).re = ‖v‖ ^ 2 := fun v => by
      have hv : ((‖v‖ ^ 2 : ℝ) : ℂ) = @inner ℂ _ _ v v := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K v).symm
      rw [← hv, Complex.ofReal_re]
    rw [h4]
    simp only [Complex.add_re, Complex.sub_re, hself_re, h3]
    ring
  have hsq_le : ‖φ - χ‖ ^ 2 ≤ eps ^ 2 := by
    rw [hnorm_sq, hφ_norm, hχ_norm]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) heps).mp hsq_le

end Corollary3Proof

open scoped Matrix ComplexConjugate ENNReal ComplexOrder in
open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (N b : ℕ) (decode : Qubits b → ℂ) (eps : ℝ), 0 < N → 0 < eps → eps < 1 / 2 →
      ∃ (a : ℕ) (c : FiniteOracleCircuit
          (fun _ : Fin 1 => Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) (fun _ => true)
          (Qubits a × Fin N)),
        (c.queryCount 0 : ℝ) ≤ C * Real.sqrt N * Real.log (2 / eps) ∧
        ∀ (U : Matrix (Fin N) (Fin N) ℂ)
          (O : (k : Fin 1) → Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N + b))
            (Qubits (Nat.clog 2 N + Nat.clog 2 N + b)) ℂ),
          U ∈ Matrix.unitaryGroup (Fin N) ℂ → IsEntryOracle U decode (O 0) →
          ∀ ψ : EuclideanSpace ℂ (Fin N), IsState ψ →
            ‖act (c.unitary O) (tensorVec (zeroKet a) ψ) -
              tensorVec (zeroKet a) (act U ψ)‖ ≤ eps := by
  obtain ⟨C_14, hC14_pos, alpha_14, halpha14_pos, _halpha14_le, h_lemma14⟩ :=
    QAlgorithms.OptimalQLSPPaper.lemma_14 1 (le_refl 1)
  let alpha : ℝ := max alpha_14 1
  have halpha_ge1 : 1 ≤ alpha := le_max_right _ _
  have halpha_ge14 : alpha_14 ≤ alpha := le_max_left _ _
  have halpha_pos : 0 < alpha := lt_of_lt_of_le zero_lt_one halpha_ge1
  obtain ⟨C_oaa, hCoaa_pos, q, h_oaa⟩ := QAlgorithms.OptimalQLSPPaper.robust_oaa alpha halpha_ge1
  let K : ℝ := max C_oaa 1
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hCoaa_le_K : C_oaa ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let C : ℝ := (q : ℝ) * C_14 * (Real.log K + 2) + 1
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge1
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro N b decode eps hN heps_pos heps_half
  let eta : ℝ := eps ^ 2 / (2 * K)
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have heta_half : eta < 1 / 2 := by
    dsimp only [eta]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have heps_sq : eps ^ 2 < 1 / 4 := by nlinarith
    nlinarith
  let decode' := Corollary3Proof.decode' decode
  obtain ⟨a_14, c_14, hq14, h14⟩ :=
    h_lemma14 (2 * N) N (b + 2) 0 decode' eta (by omega) hN (by omega) heta_pos heta_half
  let s : ℝ := alpha_14 / alpha
  have hs0 : 0 ≤ s := div_nonneg halpha14_pos.le halpha_pos.le
  have hs1 : s ≤ 1 := (div_le_one halpha_pos).mpr halpha_ge14
  let a_blk : ℕ := 2 + a_14 + 1 + 1
  let c_blk := Corollary3Proof.makeBlockCircuit hN c_14 s hs0 hs1
  obtain ⟨a', c_oaa, hqoaa, hoaa⟩ := h_oaa a_blk N
  let a : ℕ := 2 + a'
  let c := Corollary3Proof.compileOverBlock c_blk c_oaa
  refine ⟨a, c, ?_, ?_⟩
  · have hq_c : c.queryCount 0 = c_oaa.queryCount 0 * c_blk.queryCount 0 :=
      Corollary3Proof.compileOverBlock_queryCount c_blk c_oaa 0
    have hq_blk : c_blk.queryCount 0 ≤ matrixQueries c_14 :=
      Corollary3Proof.makeBlockCircuit_queryCount hN c_14 s hs0 hs1
    have hq_real : (c.queryCount 0 : ℝ) ≤ (q : ℝ) * (matrixQueries c_14 : ℝ) := by
      rw [hq_c]
      exact_mod_cast Nat.mul_le_mul hqoaa hq_blk
    have h_2_eta : 2 / eta = K * (2 / eps) ^ 2 := by
      dsimp only [eta]
      field_simp [heps_pos.ne', hK_pos.ne']
    have h_2_eps_pos : 0 < 2 / eps := div_pos (by norm_num) heps_pos
    have h_log_eta : Real.log (2 / eta) = Real.log K + 2 * Real.log (2 / eps) := by
      rw [h_2_eta, Real.log_mul hK_pos.ne' (pow_ne_zero 2 h_2_eps_pos.ne'), Real.log_pow]
      ring
    have h_eps_4 : (4 : ℝ) < 2 / eps := by
      rw [lt_div_iff₀ heps_pos]
      linarith
    have h_exp1_lt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h_log_eps_gt1 : 1 < Real.log (2 / eps) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (2 / eps) := Real.log_lt_log (Real.exp_pos 1) (lt_trans h_exp1_lt4 h_eps_4)
    have h_log_le : Real.log (2 / eta) ≤ (Real.log K + 2) * Real.log (2 / eps) := by
      rw [h_log_eta]
      nlinarith
    have h_sr_nn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have h_log_eps_nn : 0 ≤ Real.log (2 / eps) := by linarith
    calc (c.queryCount 0 : ℝ)
        ≤ (q : ℝ) * (matrixQueries c_14 : ℝ) := hq_real
      _ ≤ (q : ℝ) * (C_14 * Real.sqrt N * Real.log (2 / eta)) :=
          mul_le_mul_of_nonneg_left hq14 (Nat.cast_nonneg q)
      _ ≤ (q : ℝ) * (C_14 * Real.sqrt N * ((Real.log K + 2) * Real.log (2 / eps))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
          exact mul_le_mul_of_nonneg_left h_log_le (mul_nonneg hC14_pos.le h_sr_nn)
      _ = ((q : ℝ) * C_14 * (Real.log K + 2)) * Real.sqrt N * Real.log (2 / eps) := by ring
      _ ≤ C * Real.sqrt N * Real.log (2 / eps) := by
          have hC_ge : (q : ℝ) * C_14 * (Real.log K + 2) ≤ C := by
            dsimp only [C]; linarith
          rw [mul_assoc _ (Real.sqrt N) _, mul_assoc C (Real.sqrt N) _]
          exact mul_le_mul_of_nonneg_right hC_ge (mul_nonneg h_sr_nn h_log_eps_nn)
  · intro U O hU hO ψ hψ
    have hH_unit : IsUnit (Corollary3Proof.dilatedMat U) :=
      (Corollary3Proof.dilatedMat_unitary_props hU).1
    have hH_inv_eq : (Corollary3Proof.dilatedMat U)⁻¹ = Corollary3Proof.dilatedMat U :=
      (Corollary3Proof.dilatedMat_unitary_props hU).2
    have hH_herm : (Corollary3Proof.dilatedMat U).IsHermitian :=
      Corollary3Proof.dilatedMat_isHermitian U
    have hH_sp : IsSparse (Corollary3Proof.dilatedMat U) N :=
      Corollary3Proof.dilatedMat_isSparse_N U
    have hH_norm : specNorm (Corollary3Proof.dilatedMat U) ≤ 1 :=
      Corollary3Proof.dilatedMat_specNorm_le_one hU
    have hH_inv_norm : specNorm (Corollary3Proof.dilatedMat U)⁻¹ ≤ 1 := by
      rw [hH_inv_eq]; exact hH_norm
    have h_access : LinearSystemAccess.IsTwoSidedSparseAccess (Corollary3Proof.dilatedMat U) N
        decode' (Corollary3Proof.simO hN O 0) (Corollary3Proof.simO hN O 2)
        (Corollary3Proof.simO hN O 1) (Corollary3Proof.simO hN O 3) :=
      Corollary3Proof.simO_isTwoSidedSparseAccess hN U decode hO
    have hBE14 := h14 (Corollary3Proof.dilatedMat U) (Corollary3Proof.simO hN O)
      hH_unit hH_herm hH_sp hH_norm hH_inv_norm h_access
    have hBE_blk : IsBlockEncoding (zeroAnc a_blk) (c_blk.unitary O) alpha eta U := by
      refine ⟨Corollary3Proof.circuit_unitary_mem_unitaryGroup c_blk
          (Corollary3Proof.makeBlockCircuit_steps hN c_14 s hs0 hs1 hO.1), ?_⟩
      let f : Fin N ↪ Fin (2 * N) :=
        ⟨fun i => (Corollary3Proof.e2N N).symm (false, i), fun i j hij =>
          congrArg Prod.snd ((Corollary3Proof.e2N N).symm.injective hij)⟩
      let g : Fin N ↪ Fin (2 * N) :=
        ⟨fun j => (Corollary3Proof.e2N N).symm (true, j), fun i j hij =>
          congrArg Prod.snd ((Corollary3Proof.e2N N).symm.injective hij)⟩
      let E : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
        (alpha_14 : ℂ) • (Matrix.of fun r c =>
          c_14.unitary (Corollary3Proof.simO hN O) (zeroAnc a_14, r) (zeroAnc a_14, c)) -
          (Corollary3Proof.dilatedMat U)⁻¹
      have hE_norm : specNorm E ≤ eta := by
        simpa [E] using hBE14.2
      have hsub_eq : E.submatrix f g =
          (alpha : ℂ) • (Matrix.of fun i j =>
            c_blk.unitary O (zeroAnc a_blk, i) (zeroAnc a_blk, j)) - U := by
        ext i j
        simp only [E, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply]
        have hf : f i = (Corollary3Proof.e2N N).symm (false, i) := rfl
        have hg : g j = (Corollary3Proof.e2N N).symm (true, j) := rfl
        rw [hf, hg]
        have hblk_ij : c_blk.unitary O (zeroAnc a_blk, i) (zeroAnc a_blk, j) =
            (s : ℂ) * c_14.unitary (Corollary3Proof.simO hN O)
              (zeroAnc a_14, (Corollary3Proof.e2N N).symm (false, i))
              (zeroAnc a_14, (Corollary3Proof.e2N N).symm (true, j)) :=
          Corollary3Proof.makeBlockCircuit_entry_eq hN c_14 s hs0 hs1 O i j
        have hH_ij : (Corollary3Proof.dilatedMat U)⁻¹
            ((Corollary3Proof.e2N N).symm (false, i))
            ((Corollary3Proof.e2N N).symm (true, j)) = U i j := by
          rw [hH_inv_eq]
          simp [Corollary3Proof.dilatedMat, Corollary3Proof.dilatedBlock2]
        rw [hblk_ij, hH_ij]
        have hcoeff : (alpha : ℂ) * (s : ℂ) = (alpha_14 : ℂ) := by
          dsimp only [s]
          rw [← Complex.ofReal_mul, mul_div_cancel₀ _ halpha_pos.ne']
        rw [← mul_assoc, hcoeff]
      rw [← hsub_eq]
      exact le_trans (Corollary3Proof.specNorm_submatrix_two_inj_le f g E) hE_norm
    let O_blk : (k : Fin 1) → Matrix (BlockSlot a_blk N k) (BlockSlot a_blk N k) ℂ :=
      fun _ => c_blk.unitary O
    have hBE_oaa := hoaa U O_blk eta hU heta_pos.le hBE_blk
    have hBE_c : IsBlockEncoding (zeroAnc a) (c.unitary O) 1 (C_oaa * eta) U := by
      refine ⟨Corollary3Proof.circuit_unitary_mem_unitaryGroup c
          (Corollary3Proof.compileOverBlock_steps c_blk c_oaa
            (Corollary3Proof.makeBlockCircuit_steps hN c_14 s hs0 hs1 hO.1)), ?_⟩
      have hof : (Matrix.of fun i j => c.unitary O (zeroAnc a, i) (zeroAnc a, j)) =
          (Matrix.of fun i j => c_oaa.unitary O_blk (zeroAnc a', i) (zeroAnc a', j)) := by
        ext i j
        exact Corollary3Proof.compileOverBlock_entry_eq c_blk c_oaa O i j
      rw [hof]
      exact hBE_oaa.2
    have hδ : 2 * (C_oaa * eta) ≤ eps ^ 2 := by
      have h1 : C_oaa * eta ≤ K * eta := mul_le_mul_of_nonneg_right hCoaa_le_K heta_pos.le
      have h2 : 2 * (K * eta) = eps ^ 2 := by
        dsimp only [eta]
        field_simp [hK_pos.ne']
      linarith
    exact Corollary3Proof.blockEncoding_state_error hU hBE_c heps_pos.le hδ ψ hψ
