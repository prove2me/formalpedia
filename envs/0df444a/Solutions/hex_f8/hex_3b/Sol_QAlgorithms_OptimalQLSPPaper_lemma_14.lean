-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.lemma_14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T21:34:35.908009+00:00
-- url     : https://prove2.me/submissions/8c02bc3d-5066-4c81-aea1-9532f65a8f68
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Theorems.hex_f3.hex_07.Thm_QAlgorithms_OptimalQLSPPaper_theorem_5
import Theorems.hex_0f.hex_cc.Thm_QAlgorithms_OptimalQLSPPaper_block_inversion

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace Lemma14Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

/-! ### Section 1: Basis vectors, permutation unitaries, `specNorm`, and circuit helpers -/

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

attribute [local instance] Classical.propDecidable

private lemma kronecker_apply' {l m n p R : Type*} [Mul R]
    (A : Matrix l m R) (B : Matrix n p R) (i : l × n) (j : m × p) :
    Matrix.kronecker A B i j = A i.1 j.1 * B i.2 j.2 := by
  exact Matrix.kroneckerMap_apply (· * ·) A B i j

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

private lemma circuit_mulVec_cons {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J ctl I) (c : FiniteOracleCircuit J ctl I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (v : I → ℂ) :
    FiniteOracleCircuit.unitary (s :: c) O *ᵥ v = c.unitary O *ᵥ (s.mat O *ᵥ v) := by
  rw [circuit_unitary_cons, Matrix.mulVec_mulVec]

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
  · have hxy : ((layout y).1 = false) := hy
    simp only [hy, ↓reduceIte, Bool.false_eq_true, Matrix.one_apply]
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

private lemma stepAdj_queryCount_pred {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (k : Fin r) (s : FiniteOracleStep J ctl I) :
    (match stepAdj s with
      | .known _ => false
      | .query j _ _ _ => decide (j = k)
      | .controlledQuery j _ _ _ _ => decide (j = k)) =
    (match s with
      | .known _ => false
      | .query j _ _ _ => decide (j = k)
      | .controlledQuery j _ _ _ _ => decide (j = k)) := by
  cases s <;> rfl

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

private lemma specNorm_fromBlocks_diag_le {α γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (X : Matrix α α ℂ) (Y : Matrix γ γ ℂ) :
    specNorm (Matrix.fromBlocks X 0 0 Y) ≤ max (specNorm X) (specNorm Y) := by
  let M : ℝ := max (specNorm X) (specNorm Y)
  have hM : 0 ≤ M := le_trans (norm_nonneg X) (le_max_left _ _)
  refine specNorm_le_of_mulVec_bound _ hM fun x => ?_
  let x₁ : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i => x (Sum.inl i))
  let x₂ : EuclideanSpace ℂ γ := WithLp.toLp 2 (fun j => x (Sum.inr j))
  have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
  let y₁ : EuclideanSpace ℂ α := WithLp.toLp 2 (X *ᵥ WithLp.ofLp x₁)
  let y₂ : EuclideanSpace ℂ γ := WithLp.toLp 2 (Y *ᵥ WithLp.ofLp x₂)
  have hy_inl : ∀ i : α, (Matrix.fromBlocks X 0 0 Y *ᵥ WithLp.ofLp x) (Sum.inl i) = y₁ i := fun i => by
    simp [y₁, Matrix.fromBlocks_mulVec, x₁, Function.comp_def]
  have hy_inr : ∀ j : γ, (Matrix.fromBlocks X 0 0 Y *ᵥ WithLp.ofLp x) (Sum.inr j) = y₂ j := fun j => by
    simp [y₂, Matrix.fromBlocks_mulVec, x₂, Function.comp_def]
  have hy : ‖(WithLp.toLp 2 (Matrix.fromBlocks X 0 0 Y *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ (α ⊕ γ))‖ ^ 2 =
      ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hy_inl, hy_inr, y₁, y₂]
  have h1 : ‖y₁‖ ≤ M * ‖x₁‖ := by
    have hX := X.l2_opNorm_mulVec x₁
    change ‖y₁‖ ≤ specNorm X * ‖x₁‖ at hX
    exact le_trans hX (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x₁))
  have h2 : ‖y₂‖ ≤ M * ‖x₂‖ := by
    have hY := Y.l2_opNorm_mulVec x₂
    change ‖y₂‖ ≤ specNorm Y * ‖x₂‖ at hY
    exact le_trans hY (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x₂))
  have hy₁_sq : ‖y₁‖ ^ 2 ≤ M ^ 2 * ‖x₁‖ ^ 2 := by nlinarith [norm_nonneg y₁, norm_nonneg x₁]
  have hy₂_sq : ‖y₂‖ ^ 2 ≤ M ^ 2 * ‖x₂‖ ^ 2 := by nlinarith [norm_nonneg y₂, norm_nonneg x₂]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
  rw [mul_pow, hy, hx]
  linarith

private lemma specNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    specNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  refine specNorm_le_of_mulVec_bound _ zero_le_one fun x => ?_
  have h1 : (WithLp.toLp 2 ((1 : Matrix ι ι ℂ) *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ ι) = x := by
    ext i; simp
  rw [h1, one_mul]

private lemma specNorm_real_smul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) (X Y : Matrix ι ι ℂ) :
    specNorm ((r : ℂ) • X - Y) = r * specNorm (X - ((r⁻¹ : ℝ) : ℂ) • Y) := by
  have heq : (r : ℂ) • X - Y = (r : ℂ) • (X - ((r⁻¹ : ℝ) : ℂ) • Y) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [heq]
  change ‖(r : ℂ) • (X - ((r⁻¹ : ℝ) : ℂ) • Y)‖ = r * ‖X - ((r⁻¹ : ℝ) : ℂ) • Y‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-! ### Section 2: `theorem_5` never touches slot `4` when valid oracles exist -/

private lemma isUnit_of_isUnit_list_prod {I : Type*} [Fintype I] [DecidableEq I]
    {l : List (Matrix I I ℂ)} (hl : IsUnit l.prod) : ∀ M ∈ l, IsUnit M := by
  induction l with
  | nil => intro M hM; simp at hM
  | cons A As ih =>
      rw [List.prod_cons, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hl
      have hdet : A.det ≠ 0 ∧ As.prod.det ≠ 0 := mul_ne_zero_iff.mp (isUnit_iff_ne_zero.mp hl)
      intro M hM
      rw [List.mem_cons] at hM
      rcases hM with rfl | hMs
      · exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet.1)
      · exact ih ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet.2)) M hMs

private lemma no_slot4_of_unitary_zero_oracle {N b w a_5 : ℕ} (hN : 0 < N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (hunit : c_5.unitary (fun k : Fin 5 => if k = 4 then 0 else O k) ∈
      Matrix.unitaryGroup (Qubits a_5 × (Fin N × Fin N ⊕ Fin N)) ℂ) :
    ∀ s ∈ c_5, match s with
      | .known _ => True
      | .query k _ _ _ => k ≠ 4
      | .controlledQuery k _ _ _ _ => k ≠ 4 := by
  let O' : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ := fun k => if k = 4 then 0 else O k
  have hprod_unit : IsUnit (c_5.map (FiniteOracleStep.mat O')).reverse.prod :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      have h := Matrix.mem_unitaryGroup_iff.mp hunit
      have hdet := congrArg Matrix.det h
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  intro s hs
  have hs_unit : IsUnit (s.mat O') := by
    apply isUnit_of_isUnit_list_prod hprod_unit
    rw [List.mem_reverse, List.mem_map]
    exact ⟨s, hs, rfl⟩
  let i₀ : Qubits a_5 × (Fin N × Fin N ⊕ Fin N) := (zeroAnc a_5, Sum.inr ⟨0, hN⟩)
  cases s with
  | known _ => trivial
  | query k adj w_step layout =>
      intro hk4
      subst hk4
      have h0 : (FiniteOracleStep.query (allowControl := fun _ => true) 4 adj w_step layout).mat O' = 0 := by
        ext p q
        simp [FiniteOracleStep.mat, O']
      rw [h0] at hs_unit
      rcases hs_unit with ⟨⟨_, inv, hmul, _⟩, rfl⟩
      have := congrFun (congrFun hmul i₀) i₀
      simp at this
  | controlledQuery k hk adj w_step layout =>
      intro hk4
      subst hk4
      let p₀ : Qubits a_5 × (Fin N × Fin N ⊕ Fin N) := layout.symm (true, (layout i₀).2)
      have hrow0 : ∀ q,
          (FiniteOracleStep.controlledQuery (allowControl := fun _ => true) 4 hk adj w_step layout).mat O' p₀ q = 0 := by
        intro q
        simp only [FiniteOracleStep.mat, Matrix.submatrix_apply, p₀, Equiv.apply_symm_apply,
          controlled, Matrix.of_apply, O', ↓reduceIte]
        by_cases hq : (layout q).1 = true
        · cases adj <;> simp [hq]
        · have hne : true ≠ (layout q).1 := fun h => hq h.symm
          simp [hne]
      rcases hs_unit with ⟨⟨_, inv, hmul, _⟩, heq⟩
      have hmul' : (FiniteOracleStep.controlledQuery (allowControl := fun _ => true) 4 hk adj w_step layout).mat O' * inv = 1 := by
        simpa [← heq] using hmul
      have h0 := congrFun (congrFun hmul' p₀) p₀
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h0
      have hzero : ∑ x, (FiniteOracleStep.controlledQuery (allowControl := fun _ => true) 4 hk adj w_step layout).mat O' p₀ x * inv x p₀ = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hrow0 x, zero_mul]
      rw [hzero] at h0
      exact zero_ne_one h0

/-! ### Section 3: Padding embedding `ι`, `decomp`, `M_pad`, and `extendSubEquiv` -/

private def iotaFun (N : ℕ) : (Fin N × Fin N ⊕ Fin N) → Qubits (Nat.clog 2 N + 1) × Fin N
  | Sum.inl (i, j) => (Fin.cons true (natToBits (Nat.clog 2 N) i.val), j)
  | Sum.inr j => (zeroAnc (Nat.clog 2 N + 1), j)

private def iotaInv (N : ℕ) (p : Qubits (Nat.clog 2 N + 1) × Fin N) :
    Option (Fin N × Fin N ⊕ Fin N) :=
  if p.1 = zeroAnc (Nat.clog 2 N + 1) then some (Sum.inr p.2)
  else if h : p.1 0 = true ∧ bitsToNat (Fin.tail p.1) < N then
    some (Sum.inl (⟨bitsToNat (Fin.tail p.1), h.2⟩, p.2))
  else none

private lemma bitsToNat_natToBits_lt {n k : ℕ} (hk : k < 2 ^ n) : bitsToNat (natToBits n k) = k := by
  rw [← bitsEquivFin_apply]
  simp [natToBits, Nat.mod_eq_of_lt hk]

private lemma iotaInv_iotaFun (N : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (x : Fin N × Fin N ⊕ Fin N) : iotaInv N (iotaFun N x) = some x := by
  cases x with
  | inr j =>
      simp [iotaFun, iotaInv]
  | inl p =>
      rcases p with ⟨i, j⟩
      have hne : Fin.cons true (natToBits (Nat.clog 2 N) i.val) ≠ zeroAnc (Nat.clog 2 N + 1) := by
        intro h
        have h0 := congrFun h 0
        simp [zeroAnc] at h0
      have htail : Fin.tail (Fin.cons (α := fun _ => Bool) true (natToBits (Nat.clog 2 N) i.val)) =
          natToBits (Nat.clog 2 N) i.val := by
        funext m
        exact Fin.cons_succ (α := fun _ => Bool) true
          (fun j : Fin (Nat.clog 2 N) => natToBits (Nat.clog 2 N) i.val j) m
      have hbits : bitsToNat (natToBits (Nat.clog 2 N) i.val) = i.val :=
        bitsToNat_natToBits_lt (lt_of_lt_of_le i.isLt hN2)
      simp only [iotaFun, iotaInv, eq_false hne, ↓reduceIte]
      have hcond : Fin.cons (α := fun _ => Bool) true (natToBits (Nat.clog 2 N) i.val) 0 = true ∧
          bitsToNat (Fin.tail (Fin.cons (α := fun _ => Bool) true (natToBits (Nat.clog 2 N) i.val))) < N :=
        ⟨Fin.cons_zero _ _, by rw [htail, hbits]; exact i.isLt⟩
      simp only [eq_true hcond, ↓reduceDIte]
      congr 2
      refine Prod.ext (Fin.ext ?_) rfl
      dsimp
      rw [htail, hbits]

private lemma iotaFun_of_iotaInv_some {N : ℕ} {p : Qubits (Nat.clog 2 N + 1) × Fin N}
    {x : Fin N × Fin N ⊕ Fin N} (hx : iotaInv N p = some x) :
    iotaFun N x = p := by
  unfold iotaInv at hx
  by_cases hz : p.1 = zeroAnc (Nat.clog 2 N + 1)
  · rw [if_pos hz] at hx
    injection hx with hx'
    subst hx'
    exact Prod.ext hz.symm rfl
  · rw [if_neg hz] at hx
    by_cases ht : p.1 0 = true ∧ bitsToNat (Fin.tail p.1) < N
    · rw [dif_pos ht] at hx
      injection hx with hx'
      subst hx'
      refine Prod.ext ?_ rfl
      change Fin.cons true (natToBits (Nat.clog 2 N) (bitsToNat (Fin.tail p.1))) = p.1
      rw [natToBits_bitsToNat, ← ht.1, Fin.cons_self_tail]
    · rw [dif_neg ht] at hx
      cases hx

private def PadComp (N : ℕ) : Type :=
  {p : Qubits (Nat.clog 2 N + 1) × Fin N // iotaInv N p = none}

instance instFintypePadComp (N : ℕ) : Fintype (PadComp N) :=
  inferInstanceAs (Fintype {p : Qubits (Nat.clog 2 N + 1) × Fin N // iotaInv N p = none})

instance instDecEqPadComp (N : ℕ) : DecidableEq (PadComp N) :=
  inferInstanceAs (DecidableEq {p : Qubits (Nat.clog 2 N + 1) × Fin N // iotaInv N p = none})

private def blockEquiv (N : ℕ) :
    Qubits (Nat.clog 2 N + 1) × Fin N ≃ Fin (2 ^ (Nat.clog 2 N + 1) * N) :=
  (Equiv.prodCongr (bitsEquivFin (Nat.clog 2 N + 1)) (Equiv.refl (Fin N))).trans finProdFinEquiv

private def decompRawToFun (N : ℕ) (p : Qubits (Nat.clog 2 N + 1) × Fin N) :
    (Fin N × Fin N ⊕ Fin N) ⊕ PadComp N :=
  match h : iotaInv N p with
  | some x => Sum.inl x
  | none => Sum.inr ⟨p, h⟩

private def decompRawInvFun (N : ℕ) :
    (Fin N × Fin N ⊕ Fin N) ⊕ PadComp N → Qubits (Nat.clog 2 N + 1) × Fin N
  | Sum.inl x => iotaFun N x
  | Sum.inr q => q.1

private def decompRaw (N : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    Qubits (Nat.clog 2 N + 1) × Fin N ≃ (Fin N × Fin N ⊕ Fin N) ⊕ PadComp N where
  toFun := decompRawToFun N
  invFun := decompRawInvFun N
  left_inv p := by
    unfold decompRawToFun
    split <;> rename_i h
    · exact iotaFun_of_iotaInv_some h
    · rfl
  right_inv y := by
    cases y with
    | inl x =>
        dsimp only [decompRawInvFun, decompRawToFun]
        split <;> rename_i h
        · rw [iotaInv_iotaFun N hN2 x] at h
          injection h with hx; subst hx; rfl
        · rw [iotaInv_iotaFun N hN2 x] at h
          contradiction
    | inr q =>
        rcases q with ⟨p, hp⟩
        dsimp only [decompRawInvFun, decompRawToFun]
        split <;> rename_i h
        · rw [hp] at h; contradiction
        · rfl

private def decomp (N : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    Fin (2 ^ (Nat.clog 2 N + 1) * N) ≃ (Fin N × Fin N ⊕ Fin N) ⊕ PadComp N :=
  (blockEquiv N).symm.trans (decompRaw N hN2)

private lemma decomp_symm_inl_inr (N : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (j : Fin N) :
    (decomp N hN2).symm (Sum.inl (Sum.inr j)) =
      blockEquiv N (zeroAnc (Nat.clog 2 N + 1), j) := rfl

private def padMat {N : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin (2 ^ (Nat.clog 2 N + 1) * N)) (Fin (2 ^ (Nat.clog 2 N + 1) * N)) ℂ :=
  (Matrix.fromBlocks M 0 0 (1 : Matrix (PadComp N) (PadComp N) ℂ)).submatrix
    (decomp N hN2) (decomp N hN2)

private lemma padMat_isUnit_and_inv {N : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ} (hM : IsUnit M) :
    IsUnit (padMat hN2 M) ∧
      (padMat hN2 M)⁻¹ = padMat hN2 M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hR : padMat hN2 M * padMat hN2 M⁻¹ = 1 := by
    unfold padMat
    rw [Matrix.submatrix_mul_equiv _ _ (decomp N hN2) (decomp N hN2) (decomp N hN2),
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hMM, Matrix.mul_one,
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  refine ⟨_root_.isUnit_iff_exists_inv.mpr ⟨padMat hN2 M⁻¹, hR⟩, Matrix.inv_eq_right_inv hR⟩

private lemma specNorm_padMat_le {N : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ) :
    specNorm (padMat hN2 M) ≤ max (specNorm M) 1 := by
  refine le_trans (specNorm_submatrix_inj_le (decomp N hN2).toEmbedding _) ?_
  refine le_trans (specNorm_fromBlocks_diag_le M (1 : Matrix (PadComp N) (PadComp N) ℂ)) ?_
  exact max_le_max le_rfl specNorm_one_le

private lemma padMat_inr_entry {N : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ) (i j : Fin N) :
    padMat hN2 M (blockEquiv N (zeroAnc (Nat.clog 2 N + 1), i))
      (blockEquiv N (zeroAnc (Nat.clog 2 N + 1), j)) = M (Sum.inr i) (Sum.inr j) := by
  rw [← decomp_symm_inl_inr N hN2 i, ← decomp_symm_inl_inr N hN2 j]
  simp [padMat, Matrix.submatrix_apply]

private def idxInl {w₁ w_tot : ℕ} (hw : w₁ ≤ w_tot) (r : Fin w₁) : Fin w_tot :=
  ⟨r.val, lt_of_lt_of_le r.isLt hw⟩

private def extendSubEquiv {S J : Type*} [Fintype S] [DecidableEq S]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (P : S → Prop) [DecidablePred P] (w₁ w_tot : ℕ)
    (hcard : Fintype.card S = Fintype.card J * w_tot)
    (e₁ : {x : S // P x} ≃ J × Fin w₁) :
    S ≃ J × Fin w_tot :=
  let hw : w₁ ≤ w_tot := by
    have h1 : Fintype.card J * w₁ = Fintype.card {x : S // P x} := by
      rw [Fintype.card_congr e₁, Fintype.card_prod, Fintype.card_fin]
    have h2 : Fintype.card J * w₁ ≤ Fintype.card J * w_tot := by
      rw [h1, ← hcard]
      exact Fintype.card_subtype_le P
    exact Nat.le_of_mul_le_mul_left h2 Fintype.card_pos
  let hcompl : Fintype.card {x : S // ¬ P x} = Fintype.card (J × Fin (w_tot - w₁)) := by
    have hsum := Fintype.card_subtype_compl P
    have h1 : Fintype.card {x : S // P x} = Fintype.card J * w₁ := by
      rw [Fintype.card_congr e₁, Fintype.card_prod, Fintype.card_fin]
    rw [hsum, hcard, h1, ← Nat.mul_sub_left_distrib, Fintype.card_prod, Fintype.card_fin]
  let e₂ : {x : S // ¬ P x} ≃ J × Fin (w_tot - w₁) := Fintype.equivOfCardEq hcompl
  let eSum : (J × Fin w₁) ⊕ (J × Fin (w_tot - w₁)) ≃ J × Fin w_tot :=
    (Equiv.prodSumDistrib J (Fin w₁) (Fin (w_tot - w₁))).symm.trans
      (Equiv.prodCongr (Equiv.refl J) (finSumFinEquiv.trans (finCongr (by omega))))
  (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr e₁ e₂).trans eSum)

private lemma extendSubEquiv_symm_inl {S J : Type*} [Fintype S] [DecidableEq S]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (P : S → Prop) [DecidablePred P] (w₁ w_tot : ℕ)
    (hcard : Fintype.card S = Fintype.card J * w_tot)
    (e₁ : {x : S // P x} ≃ J × Fin w₁)
    (hw : w₁ ≤ w_tot) (j : J) (r : Fin w₁) :
    (extendSubEquiv P w₁ w_tot hcard e₁).symm (j, idxInl hw r) = (e₁.symm (j, r)).1 := by
  have hfin : (finCongr (show w₁ + (w_tot - w₁) = w_tot by omega)).symm (idxInl hw r) =
      finSumFinEquiv (Sum.inl r) := by
    apply Fin.ext
    simp [idxInl, finSumFinEquiv]
  dsimp only [extendSubEquiv]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, hfin,
    Equiv.symm_apply_apply]
  rfl

private lemma extendSubEquiv_apply_pos {S J : Type*} [Fintype S] [DecidableEq S]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (P : S → Prop) [DecidablePred P] (w₁ w_tot : ℕ)
    (hcard : Fintype.card S = Fintype.card J * w_tot)
    (e₁ : {x : S // P x} ≃ J × Fin w₁)
    (hw : w₁ ≤ w_tot) {x : S} (hx : P x) :
    extendSubEquiv P w₁ w_tot hcard e₁ x = ((e₁ ⟨x, hx⟩).1, idxInl hw (e₁ ⟨x, hx⟩).2) := by
  apply (extendSubEquiv P w₁ w_tot hcard e₁).symm.injective
  rw [Equiv.symm_apply_apply, extendSubEquiv_symm_inl P w₁ w_tot hcard e₁ hw]
  simp

/-! ### Section 4: `liftCircuit` (tensoring with `1_R`) and `controlCircuit` -/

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

private lemma liftStep_queryCount_pred {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {I R I' : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype I'] [DecidableEq I'] (e : I' ≃ R × I)
    (k : Fin r) (s : FiniteOracleStep J (fun _ => true) I) :
    (match liftStep e s with
      | .known _ => false
      | .query j _ _ _ => decide (j = k)
      | .controlledQuery j _ _ _ _ => decide (j = k)) =
    (match s with
      | .known _ => false
      | .query j _ _ _ => decide (j = k)
      | .controlledQuery j _ _ _ _ => decide (j = k)) := by
  cases s <;> rfl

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

/-! ### Section 5: `padCircuit` lifting `c_5` to `Qubits a_M × Fin n_block` -/

private def bool2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun q := (q 0, q 1)
  invFun p := ![p.1, p.2]
  left_inv q := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨b0, b1⟩; rfl

private abbrev AM (N b a_5 : ℕ) := 2 + (a_5 + (2 * Nat.clog 2 N + b))
private abbrev NBlock (N : ℕ) := 2 ^ (Nat.clog 2 N + 1) * N
private abbrev I5 (N a_5 : ℕ) := Qubits a_5 × (Fin N × Fin N ⊕ Fin N)
private abbrev IM (N b a_5 : ℕ) := Qubits (AM N b a_5) × Fin (NBlock N)
private abbrev SM (N b a_5 : ℕ) := Bool × Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)

private def eM (N b a_5 : ℕ) :
    IM N b a_5 ≃ (Bool × Bool) × (Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)) where
  toFun p :=
    let q := qubitsAppendEquiv 2 (a_5 + (2 * Nat.clog 2 N + b)) p.1
    let r := qubitsAppendEquiv a_5 (2 * Nat.clog 2 N + b) q.2
    (bool2Equiv q.1, (r.1, r.2, p.2))
  invFun c :=
    ((qubitsAppendEquiv 2 (a_5 + (2 * Nat.clog 2 N + b))).symm
      (bool2Equiv.symm c.1, (qubitsAppendEquiv a_5 (2 * Nat.clog 2 N + b)).symm (c.2.1, c.2.2.1)),
     c.2.2.2)
  left_inv p := by rcases p with ⟨q, s⟩; dsimp only; simp
  right_inv c := by rcases c with ⟨⟨b0, b1⟩, q5, qr, s⟩; dsimp only; simp

private lemma eM_symm_zeroAnc (N b a_5 : ℕ) (s : Fin (NBlock N)) :
    (eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc (2 * Nat.clog 2 N + b), s)) =
      (zeroAnc (AM N b a_5), s) := by
  apply (eM N b a_5).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change bool2Equiv (fun i : Fin 2 =>
      zeroAnc (AM N b a_5) (Fin.castAdd (a_5 + (2 * Nat.clog 2 N + b)) i)) = (false, false); rfl
  · apply Prod.ext
    · funext i; rfl
    · apply Prod.ext
      · funext i; rfl
      · rfl

private def eMFlag (N b a_5 : ℕ) : IM N b a_5 ≃ Bool × SM N b a_5 :=
  (eM N b a_5).trans (Equiv.prodAssoc Bool Bool _)

private def eMTof (N b a_5 : ℕ) : IM N b a_5 ≃ Bool × SM N b a_5 :=
  (eM N b a_5).trans
    ((Equiv.prodCongr (Equiv.prodComm Bool Bool) (Equiv.refl _)).trans
      (Equiv.prodAssoc Bool Bool _))

private def liftState {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (flag tof : Bool) (q_rest : Qubits (2 * Nat.clog 2 N + b)) (i_5 : I5 N a_5) : IM N b a_5 :=
  (eM N b a_5).symm ((flag, tof), (i_5.1, q_rest, (decomp N hN2).symm (Sum.inl i_5.2)))

private def initEquivInner {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    (Bool × Bool) × (Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)) ≃
      (Bool × Bool) × (Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)) where
  toFun c := ((xor c.1.1 (decomp N hN2 c.2.2.2).isLeft, c.1.2), c.2)
  invFun c := ((xor c.1.1 (decomp N hN2 c.2.2.2).isLeft, c.1.2), c.2)
  left_inv c := by rcases c with ⟨⟨b0, b1⟩, q5, qr, s⟩; simp [Bool.xor_assoc]
  right_inv c := by rcases c with ⟨⟨b0, b1⟩, q5, qr, s⟩; simp [Bool.xor_assoc]

private def initEquiv {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    IM N b a_5 ≃ IM N b a_5 :=
  (eM N b a_5).trans ((initEquivInner hN2).trans (eM N b a_5).symm)

private def padKnownMat {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (U : Matrix (I5 N a_5) (I5 N a_5) ℂ) : Matrix (IM N b a_5) (IM N b a_5) ℂ :=
  Matrix.of fun p q =>
    let cp := eM N b a_5 p
    let cq := eM N b a_5 q
    match decomp N hN2 cp.2.2.2, decomp N hN2 cq.2.2.2 with
    | Sum.inl xp, Sum.inl xq =>
        if cp.1 = cq.1 ∧ cp.2.2.1 = cq.2.2.1 then
          if cp.1.1 then U (cp.2.1, xp) (cq.2.1, xq)
          else (1 : Matrix (I5 N a_5) (I5 N a_5) ℂ) (cp.2.1, xp) (cq.2.1, xq)
        else 0
    | Sum.inr yp, Sum.inr yq =>
        if cp.1 = cq.1 ∧ cp.2.1 = cq.2.1 ∧ cp.2.2.1 = cq.2.2.1 ∧ yp = yq then 1 else 0
    | _, _ => 0

private lemma padKnownMat_apply {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (U : Matrix (I5 N a_5) (I5 N a_5) ℂ) (p q : IM N b a_5) :
    padKnownMat hN2 U p q =
      match decomp N hN2 (eM N b a_5 p).2.2.2, decomp N hN2 (eM N b a_5 q).2.2.2 with
      | Sum.inl xp, Sum.inl xq =>
          if (eM N b a_5 p).1 = (eM N b a_5 q).1 ∧ (eM N b a_5 p).2.2.1 = (eM N b a_5 q).2.2.1 then
            if (eM N b a_5 p).1.1 then U ((eM N b a_5 p).2.1, xp) ((eM N b a_5 q).2.1, xq)
            else (1 : Matrix (I5 N a_5) (I5 N a_5) ℂ) ((eM N b a_5 p).2.1, xp) ((eM N b a_5 q).2.1, xq)
          else 0
      | Sum.inr yp, Sum.inr yq =>
          if (eM N b a_5 p).1 = (eM N b a_5 q).1 ∧ (eM N b a_5 p).2.1 = (eM N b a_5 q).2.1 ∧
              (eM N b a_5 p).2.2.1 = (eM N b a_5 q).2.2.1 ∧ yp = yq then 1 else 0
      | _, _ => 0 := rfl

private lemma padKnownMat_mem_unitary {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {U : Matrix (I5 N a_5) (I5 N a_5) ℂ} (hU : U ∈ Matrix.unitaryGroup (I5 N a_5) ℂ) :
    padKnownMat hN2 U ∈ Matrix.unitaryGroup (IM N b a_5) ℂ := by
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [← Fintype.sum_equiv (eM N b a_5).symm _ _ (fun _ => rfl)]
  set cp := eM N b a_5 p
  set cq := eM N b a_5 q
  have hterm : ∀ c,
      padKnownMat hN2 U p ((eM N b a_5).symm c) * (padKnownMat hN2 U)ᴴ ((eM N b a_5).symm c) q =
        match decomp N hN2 cp.2.2.2, decomp N hN2 c.2.2.2, decomp N hN2 cq.2.2.2 with
        | Sum.inl xp, Sum.inl xc, Sum.inl xq =>
            if cp.1 = c.1 ∧ cp.2.2.1 = c.2.2.1 ∧ cq.1 = c.1 ∧ cq.2.2.1 = c.2.2.1 then
              if cp.1.1 then U (cp.2.1, xp) (c.2.1, xc) * star (U (cq.2.1, xq) (c.2.1, xc))
              else if cp.2.1 = c.2.1 ∧ xp = xc ∧ cq.2.1 = c.2.1 ∧ xq = xc then 1 else 0
            else 0
        | Sum.inr yp, Sum.inr yc, Sum.inr yq =>
            if cp.1 = c.1 ∧ cp.2.1 = c.2.1 ∧ cp.2.2.1 = c.2.2.1 ∧ yp = yc ∧
               cq.1 = c.1 ∧ cq.2.1 = c.2.1 ∧ cq.2.2.1 = c.2.2.1 ∧ yq = yc then 1 else 0
        | _, _, _ => 0 := fun c => by
    rw [Matrix.conjTranspose_apply, padKnownMat_apply, padKnownMat_apply]
    simp only [Equiv.apply_symm_apply]
    have hcp : eM N b a_5 p = cp := rfl
    have hcq : eM N b a_5 q = cq := rfl
    rw [hcp, hcq]
    cases decomp N hN2 cp.2.2.2 <;> cases decomp N hN2 c.2.2.2 <;> cases decomp N hN2 cq.2.2.2 <;>
      try (dsimp only; simp only [zero_mul, mul_zero, star_zero])
    · rename_i xp xc xq
      by_cases hp : cp.1 = c.1 ∧ cp.2.2.1 = c.2.2.1
      · by_cases hq : cq.1 = c.1 ∧ cq.2.2.1 = c.2.2.1
        · simp [hp, hq]
          cases c.1.1
          · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply, Prod.ext_iff]
            by_cases ha : cp.2.1 = c.2.1 ∧ xp = xc <;>
              by_cases hb : cq.2.1 = c.2.1 ∧ xq = xc <;>
              simp [ha, hb]
          · rfl
        · have hnot : ¬ (cp.1 = c.1 ∧ cp.2.2.1 = c.2.2.1 ∧ cq.1 = c.1 ∧ cq.2.2.1 = c.2.2.1) :=
            fun h => hq ⟨h.2.2.1, h.2.2.2⟩
          simp [hp, hq]
      · have hnot : ¬ (cp.1 = c.1 ∧ cp.2.2.1 = c.2.2.1 ∧ cq.1 = c.1 ∧ cq.2.2.1 = c.2.2.1) :=
          fun h => hp ⟨h.1, h.2.1⟩
        simp [hp, hnot]
    · rename_i yp yc yq
      by_cases hp : cp.1 = c.1 ∧ cp.2.1 = c.2.1 ∧ cp.2.2.1 = c.2.2.1 ∧ yp = yc
      · by_cases hq : cq.1 = c.1 ∧ cq.2.1 = c.2.1 ∧ cq.2.2.1 = c.2.2.1 ∧ yq = yc
        · simp [hp, hq]
        · have hnot : ¬ (cp.1 = c.1 ∧ cp.2.1 = c.2.1 ∧ cp.2.2.1 = c.2.2.1 ∧ yp = yc ∧
              cq.1 = c.1 ∧ cq.2.1 = c.2.1 ∧ cq.2.2.1 = c.2.2.1 ∧ yq = yc) :=
            fun h => hq ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
          simp [hp, hq]
      · have hnot : ¬ (cp.1 = c.1 ∧ cp.2.1 = c.2.1 ∧ cp.2.2.1 = c.2.2.1 ∧ yp = yc ∧
            cq.1 = c.1 ∧ cq.2.1 = c.2.1 ∧ cq.2.2.1 = c.2.2.1 ∧ yq = yc) :=
          fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        simp [hp, hnot]
  simp_rw [hterm]
  have hsum_inr : ∀ (xp xq : Fin N × Fin N ⊕ Fin N),
      (∑ c : (Bool × Bool) × Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N),
        match (Sum.inl xp : (Fin N × Fin N ⊕ Fin N) ⊕ PadComp N), decomp N hN2 c.2.2.2,
            (Sum.inl xq : (Fin N × Fin N ⊕ Fin N) ⊕ PadComp N) with
        | Sum.inl xp, Sum.inl xc, Sum.inl xq =>
            if cp.1 = c.1 ∧ cp.2.2.1 = c.2.2.1 ∧ cq.1 = c.1 ∧ cq.2.2.1 = c.2.2.1 then
              if cp.1.1 then U (cp.2.1, xp) (c.2.1, xc) * star (U (cq.2.1, xq) (c.2.1, xc))
              else if cp.2.1 = c.2.1 ∧ xp = xc ∧ cq.2.1 = c.2.1 ∧ xq = xc then 1 else 0
            else 0
        | Sum.inr yp, Sum.inr yc, Sum.inr yq =>
            if cp.1 = c.1 ∧ cp.2.1 = c.2.1 ∧ cp.2.2.1 = c.2.2.1 ∧ yp = yc ∧
               cq.1 = c.1 ∧ cq.2.1 = c.2.1 ∧ cq.2.2.1 = c.2.2.1 ∧ yq = yc then 1 else 0
        | _, _, _ => 0) =
      if cp.1 = cq.1 ∧ cp.2.2.1 = cq.2.2.1 then
        if cp.2.1 = cq.2.1 ∧ xp = xq then (1 : ℂ) else 0
      else 0 := fun xp xq => by
    by_cases hkey : cp.1 = cq.1 ∧ cp.2.2.1 = cq.2.2.1
    · rw [if_pos hkey]
      let eC : ((Bool × Bool) × Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)) ≃
          ((Bool × Bool) × Qubits (2 * Nat.clog 2 N + b)) × ((Fin N × Fin N ⊕ Fin N) ⊕ PadComp N) × Qubits a_5 :=
        { toFun := fun c => ((c.1, c.2.2.1), (decomp N hN2 c.2.2.2, c.2.1))
          invFun := fun z => (z.1.1, (z.2.2, z.1.2, (decomp N hN2).symm z.2.1))
          left_inv := fun c => by rcases c with ⟨a, b', c', d⟩; simp
          right_inv := fun z => by rcases z with ⟨⟨a, c'⟩, ⟨d, b'⟩⟩; simp }
      have heC : ∀ z : ((Bool × Bool) × Qubits (2 * Nat.clog 2 N + b)) ×
          ((Fin N × Fin N ⊕ Fin N) ⊕ PadComp N) × Qubits a_5,
          eC.symm z = (z.1.1, (z.2.2, z.1.2, (decomp N hN2).symm z.2.1)) := fun _ => rfl
      rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl)]
      simp_rw [heC, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (cp.1, cp.2.2.1)]
      · rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
        have hzero_inr : (∑ yc : PadComp N, ∑ q5 : Qubits a_5, (0 : ℂ)) = 0 := by simp
        rw [hzero_inr, add_zero]
        simp only [hkey.1.symm, hkey.2.symm, and_self, ↓reduceIte]
        rw [Finset.sum_comm]
        have hsum_prod : (∑ y : Qubits a_5, ∑ x : Fin N × Fin N ⊕ Fin N,
            if cp.1.1 = true then U (cp.2.1, xp) (y, x) * star (U (cq.2.1, xq) (y, x))
            else if cp.2.1 = y ∧ xp = x ∧ cq.2.1 = y ∧ xq = x then (1 : ℂ) else 0) =
            ∑ z : I5 N a_5,
              if cp.1.1 = true then U (cp.2.1, xp) z * star (U (cq.2.1, xq) z)
              else if cp.2.1 = z.1 ∧ xp = z.2 ∧ cq.2.1 = z.1 ∧ xq = z.2 then (1 : ℂ) else 0 :=
          (Fintype.sum_prod_type (fun z : I5 N a_5 =>
            if cp.1.1 = true then U (cp.2.1, xp) z * star (U (cq.2.1, xq) z)
            else if cp.2.1 = z.1 ∧ xp = z.2 ∧ cq.2.1 = z.1 ∧ xq = z.2 then (1 : ℂ) else 0)).symm
        rw [hsum_prod]
        cases cp.1.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single (cp.2.1, xp)]
          · congr 1
            exact propext ⟨fun h => ⟨h.2.2.1.symm, h.2.2.2.symm⟩, fun h => ⟨rfl, rfl, h.1.symm, h.2.symm⟩⟩
          · intro z _ hz
            have hne : ¬ (cp.2.1 = z.1 ∧ xp = z.2 ∧ cq.2.1 = z.1 ∧ xq = z.2) :=
              fun h => hz (Prod.ext h.1.symm h.2.1.symm)
            rw [if_neg hne]
          · intro hz; exact False.elim (hz (Finset.mem_univ _))
        · simp only [↓reduceIte]
          have hU' := congrFun (congrFun hU_mul (cp.2.1, xp)) (cq.2.1, xq)
          simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Prod.ext_iff] at hU'
          simpa using hU'
      · intro k _ hk
        refine Finset.sum_eq_zero fun z _ => ?_
        cases z.1 with
        | inl val =>
            have hne : ¬ (cp.1 = k.1 ∧ cp.2.2.1 = k.2 ∧ cq.1 = k.1 ∧ cq.2.2.1 = k.2) :=
              fun h => hk (Prod.ext h.1.symm h.2.1.symm)
            dsimp only
            rw [if_neg hne]
        | inr val => rfl
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    · rw [if_neg hkey]
      refine Finset.sum_eq_zero fun c _ => ?_
      cases decomp N hN2 c.2.2.2
      · simp [show ¬ (cp.1 = c.1 ∧ cp.2.2.1 = c.2.2.1 ∧ cq.1 = c.1 ∧ cq.2.2.1 = c.2.2.1) from
          fun h => hkey ⟨h.1.trans h.2.2.1.symm, h.2.1.trans h.2.2.2.symm⟩]
      · rfl
  cases hp : decomp N hN2 cp.2.2.2 with
  | inl xp =>
      cases hq : decomp N hN2 cq.2.2.2 with
      | inl xq =>
          rw [hsum_inr xp xq]
          by_cases hpq : p = q
          · subst hpq
            have hxpq : xp = xq := Sum.inl.inj (hp.symm.trans hq)
            simp [cp, cq, hxpq]
          · rw [if_neg hpq]
            by_cases h1 : cp.1 = cq.1 ∧ cp.2.2.1 = cq.2.2.1
            · have h2 : ¬ (cp.2.1 = cq.2.1 ∧ xp = xq) := by
                intro h
                apply hpq
                apply (eM N b a_5).injective
                apply Prod.ext h1.1
                apply Prod.ext h.1
                apply Prod.ext h1.2
                apply (decomp N hN2).injective
                rw [hp, hq, h.2]
              simp [h1, h2]
            · simp [h1]
      | inr yq =>
          have hpq : p ≠ q := fun h => by
            have := congrArg (fun z => decomp N hN2 (eM N b a_5 z).2.2.2) h
            change decomp N hN2 cp.2.2.2 = decomp N hN2 cq.2.2.2 at this
            rw [hp, hq] at this; cases this
          rw [if_neg hpq]
          refine Finset.sum_eq_zero fun c _ => ?_
          cases decomp N hN2 c.2.2.2 <;> rfl
  | inr yp =>
      cases hq : decomp N hN2 cq.2.2.2 with
      | inl xq =>
          have hpq : p ≠ q := fun h => by
            have := congrArg (fun z => decomp N hN2 (eM N b a_5 z).2.2.2) h
            change decomp N hN2 cp.2.2.2 = decomp N hN2 cq.2.2.2 at this
            rw [hp, hq] at this; cases this
          rw [if_neg hpq]
          refine Finset.sum_eq_zero fun c _ => ?_
          cases decomp N hN2 c.2.2.2 <;> rfl
      | inr yq =>
          let target : (Bool × Bool) × Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N) :=
            (cp.1, (cp.2.1, cp.2.2.1, (decomp N hN2).symm (Sum.inr yp)))
          rw [Finset.sum_eq_single target]
          · have hdt : decomp N hN2 target.2.2.2 = Sum.inr yp := by simp [target]
            rw [hdt]
            by_cases hpq : p = q
            · subst hpq
              have heq : yp = yq := Sum.inr.inj (hp.symm.trans hq)
              simp [target, heq, cp, cq]
            · rw [if_neg hpq]
              have hne : ¬ (cq.1 = cp.1 ∧ cq.2.1 = cp.2.1 ∧ cq.2.2.1 = cp.2.2.1 ∧ yq = yp) := by
                intro h
                apply hpq
                apply (eM N b a_5).injective
                exact Prod.ext h.1.symm (Prod.ext h.2.1.symm (Prod.ext h.2.2.1.symm
                  ((decomp N hN2).injective (by rw [hp, hq, h.2.2.2]))))
              simp [target, hne]
          · intro c _ hc
            cases hdc : decomp N hN2 c.2.2.2 with
            | inl xc => rfl
            | inr yc =>
                have hne : ¬ (cp.1 = c.1 ∧ cp.2.1 = c.2.1 ∧ cp.2.2.1 = c.2.2.1 ∧ yp = yc ∧
                    cq.1 = c.1 ∧ cq.2.1 = c.2.1 ∧ cq.2.2.1 = c.2.2.1 ∧ yq = yc) := by
                  intro h
                  apply hc
                  exact Prod.ext h.1.symm (Prod.ext h.2.1.symm (Prod.ext h.2.2.1.symm
                    ((decomp N hN2).injective (by simp [target, hdc, h.2.2.2.1]))))
                simp [hne]
          · intro ht; exact False.elim (ht (Finset.mem_univ _))

private lemma oracleWidths_le_of_ne_four {N b w : ℕ} {k : Fin 5} (hk : k ≠ 4) :
    OptimalQLSP.oracleWidths N b w k ≤ 2 * Nat.clog 2 N + b := by
  fin_cases k <;> simp [OptimalQLSP.oracleWidths] at * <;> omega

private lemma padCard_S {N b w a_5 : ℕ} {k : Fin 5} (hk : k ≠ 4) :
    Fintype.card (SM N b a_5) = Fintype.card (OptimalQLSP.OracleRegisters N b w k) *
      (2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N) := by
  simp only [SM, OptimalQLSP.OracleRegisters, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin]
  have hwidth : OptimalQLSP.oracleWidths N b w k ≤ 1 + a_5 + (2 * Nat.clog 2 N + b) :=
    le_trans (oracleWidths_le_of_ne_four hk) (by omega)
  have hpow : 2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b)) =
      2 ^ OptimalQLSP.oracleWidths N b w k *
        2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) := by
    rw [← pow_add, Nat.add_sub_cancel' hwidth]
  calc 2 * (2 ^ a_5 * (2 ^ (2 * Nat.clog 2 N + b) * NBlock N))
      = 2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b)) * NBlock N := by
          rw [pow_add (2 : ℕ) (1 + a_5), pow_add (2 : ℕ) 1 a_5, pow_one]; ring
    _ = 2 ^ OptimalQLSP.oracleWidths N b w k *
          (2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N) := by
          rw [hpow, mul_assoc]

private def decompOrDefault {N : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (s : Fin (NBlock N)) : Fin N × Fin N ⊕ Fin N :=
  match decomp N hN2 s with
  | Sum.inl x => x
  | Sum.inr _ => Sum.inr ⟨0, hN⟩

private lemma decompOrDefault_inl {N : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {s : Fin (NBlock N)} {x : Fin N × Fin N ⊕ Fin N} (hs : decomp N hN2 s = Sum.inl x) :
    decompOrDefault hN hN2 s = x := by
  simp [decompOrDefault, hs]

private def padQueryPred {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (p : SM N b a_5) : Prop :=
  (decomp N hN2 p.2.2.2).isLeft = true

private def padQuerySub {N b a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    {p : SM N b a_5 // padQueryPred hN2 p} ≃
      (Bool × Qubits (2 * Nat.clog 2 N + b)) × I5 N a_5 where
  toFun q := ((q.1.1, q.1.2.2.1), (q.1.2.1, decompOrDefault hN hN2 q.1.2.2.2))
  invFun r := ⟨(r.1.1, r.2.1, r.1.2, (decomp N hN2).symm (Sum.inl r.2.2)), by simp [padQueryPred]⟩
  left_inv q := by
    rcases q with ⟨⟨tof, q5, qr, s⟩, hq⟩
    apply Subtype.ext
    dsimp only
    cases hs : decomp N hN2 s with
    | inl x =>
        rw [decompOrDefault_inl hN hN2 hs]
        have hs' : (decomp N hN2).symm (Sum.inl x) = s := by rw [← hs, Equiv.symm_apply_apply]
        rw [hs']
    | inr y => simp [padQueryPred, hs] at hq
  right_inv r := by
    rcases r with ⟨⟨tof, qr⟩, ⟨q5, x⟩⟩
    dsimp only
    have h_inl : ∀ z, decompOrDefault hN hN2 ((decomp N hN2).symm (Sum.inl z)) = z :=
      fun z => decompOrDefault_inl hN hN2 (by simp)
    rw [h_inl]

private def padQueryE1 {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {k : Fin 5} (w_5 : ℕ) (layout_5 : I5 N a_5 ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_5) :
    {p : SM N b a_5 // padQueryPred hN2 p} ≃
      OptimalQLSP.OracleRegisters N b w k × Fin (w_5 * (2 * 2 ^ (2 * Nat.clog 2 N + b))) :=
  let eW1 : Fin w_5 × (Bool × Qubits (2 * Nat.clog 2 N + b)) ≃
      Fin (w_5 * (2 * 2 ^ (2 * Nat.clog 2 N + b))) :=
    (Equiv.prodCongr (Equiv.refl (Fin w_5))
      ((Equiv.prodCongr finTwoEquiv.symm (bitsEquivFin (2 * Nat.clog 2 N + b))).trans finProdFinEquiv)).trans
      finProdFinEquiv
  (padQuerySub hN hN2).trans
    ((Equiv.prodComm _ _).trans ((Equiv.prodCongr layout_5 (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) eW1))))

private def padQueryLayout {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {k : Fin 5} (hk : k ≠ 4) (w_5 : ℕ)
    (layout_5 : I5 N a_5 ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_5) :
    IM N b a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k ×
      Fin (2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N)) :=
  let w_M := 2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N
  let e_S : SM N b a_5 ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_M :=
    extendSubEquiv (padQueryPred hN2) (w_5 * (2 * 2 ^ (2 * Nat.clog 2 N + b))) w_M (padCard_S hk)
      (padQueryE1 hN hN2 w_5 layout_5)
  (eMFlag N b a_5).trans (Equiv.prodCongr (Equiv.refl Bool) e_S)

private def padCtlTofInner {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (ctlPred : I5 N a_5 → Bool) :
    (Bool × Bool) × (Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)) ≃
      (Bool × Bool) × (Qubits a_5 × Qubits (2 * Nat.clog 2 N + b) × Fin (NBlock N)) where
  toFun c := match decomp N hN2 c.2.2.2 with
    | Sum.inl x => ((c.1.1, xor c.1.2 (c.1.1 && ctlPred (c.2.1, x))), c.2)
    | Sum.inr _ => c
  invFun c := match decomp N hN2 c.2.2.2 with
    | Sum.inl x => ((c.1.1, xor c.1.2 (c.1.1 && ctlPred (c.2.1, x))), c.2)
    | Sum.inr _ => c
  left_inv c := by
    rcases c with ⟨⟨b0, b1⟩, q5, qr, s⟩
    dsimp only
    cases h : decomp N hN2 s with
    | inl x => simp [h, Bool.xor_assoc]
    | inr y => simp [h]
  right_inv c := by
    rcases c with ⟨⟨b0, b1⟩, q5, qr, s⟩
    dsimp only
    cases h : decomp N hN2 s with
    | inl x => simp [h, Bool.xor_assoc]
    | inr y => simp [h]

private def padCtlTof {N b a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (ctlPred : I5 N a_5 → Bool) :
    IM N b a_5 ≃ IM N b a_5 :=
  (eM N b a_5).trans ((padCtlTofInner hN2 ctlPred).trans (eM N b a_5).symm)

private def padCtlPred {N b w a_5 : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) {k : Fin 5} {w_5 : ℕ}
    (layout_5 : I5 N a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_5))
    (p : SM N b a_5) : Prop :=
  p.1 = true ∧ ∃ x, decomp N hN2 p.2.2.2 = Sum.inl x ∧ (layout_5 (p.2.1, x)).1 = true

private def padCtlSub {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {k : Fin 5} (w_5 : ℕ)
    (layout_5 : I5 N a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_5)) :
    {p : SM N b a_5 // padCtlPred hN2 layout_5 p} ≃
      Qubits (2 * Nat.clog 2 N + b) × (OptimalQLSP.OracleRegisters N b w k × Fin w_5) where
  toFun q := (q.1.2.2.1, (layout_5 (q.1.2.1, decompOrDefault hN hN2 q.1.2.2.2)).2)
  invFun r :=
    let i5 := layout_5.symm (true, r.2)
    ⟨(true, i5.1, r.1, (decomp N hN2).symm (Sum.inl i5.2)), ⟨rfl, i5.2, by simp, by simp [i5]⟩⟩
  left_inv q := by
    rcases q with ⟨⟨flag, q5, qr, s⟩, ⟨hfl, x, hx, hctl⟩⟩
    cases hfl
    apply Subtype.ext
    dsimp only
    rw [decompOrDefault_inl hN hN2 hx]
    have hlay : (true, (layout_5 (q5, x)).2) = layout_5 (q5, x) := by
      rw [← hctl, Prod.mk.eta]
    rw [hlay, Equiv.symm_apply_apply]
    have hs' : (decomp N hN2).symm (Sum.inl x) = s := by rw [← hx, Equiv.symm_apply_apply]
    rw [hs']
  right_inv r := by
    rcases r with ⟨qr, j, r⟩
    dsimp only
    have h_inl : ∀ z, decompOrDefault hN hN2 ((decomp N hN2).symm (Sum.inl z)) = z :=
      fun z => decompOrDefault_inl hN hN2 (by simp)
    rw [h_inl]
    simp

private def padCtlE1 {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {k : Fin 5} (w_5 : ℕ)
    (layout_5 : I5 N a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_5)) :
    {p : SM N b a_5 // padCtlPred hN2 layout_5 p} ≃
      OptimalQLSP.OracleRegisters N b w k × Fin (w_5 * 2 ^ (2 * Nat.clog 2 N + b)) :=
  let eW1 : Fin w_5 × Qubits (2 * Nat.clog 2 N + b) ≃ Fin (w_5 * 2 ^ (2 * Nat.clog 2 N + b)) :=
    (Equiv.prodCongr (Equiv.refl (Fin w_5)) (bitsEquivFin (2 * Nat.clog 2 N + b))).trans finProdFinEquiv
  (padCtlSub hN hN2 w_5 layout_5).trans
    ((Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) eW1)))

private def padCtlLayout {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    {k : Fin 5} (hk : k ≠ 4) (w_5 : ℕ)
    (layout_5 : I5 N a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_5)) :
    IM N b a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k ×
      Fin (2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N)) :=
  let w_M := 2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N
  let e_S : SM N b a_5 ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_M :=
    extendSubEquiv (padCtlPred hN2 layout_5) (w_5 * 2 ^ (2 * Nat.clog 2 N + b)) w_M (padCard_S hk)
      (padCtlE1 hN hN2 w_5 layout_5)
  (eMTof N b a_5).trans (Equiv.prodCongr (Equiv.refl Bool) e_S)

private def padStep {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5) →
      FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5)
  | .known U => [ .known ⟨padKnownMat hN2 U, padKnownMat_mem_unitary hN2 U.2⟩ ]
  | .query k adj w_5 layout_5 =>
      if hk : k = 4 then []
      else [ .controlledQuery k rfl adj _ (padQueryLayout hN hN2 hk w_5 layout_5) ]
  | .controlledQuery k _ adj w_5 layout_5 =>
      if hk : k = 4 then []
      else
        let tof := padCtlTof (N := N) (b := b) (a_5 := a_5) hN2 (fun i5 => (layout_5 i5).1)
        [ .known ⟨permMat tof, permMat_mem_unitaryGroup tof⟩,
          .controlledQuery k rfl adj _ (padCtlLayout hN hN2 hk w_5 layout_5),
          .known ⟨permMat tof, permMat_mem_unitaryGroup tof⟩ ]

private def padCircuit {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5)) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5) :=
  let init := initEquiv (N := N) (b := b) (a_5 := a_5) hN2
  [ .known ⟨permMat init, permMat_mem_unitaryGroup init⟩ ] ++
    c_5.flatMap (padStep hN hN2) ++
    [ .known ⟨permMat init, permMat_mem_unitaryGroup init⟩ ]

private lemma padStep_queryCount {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5))
    {k : Fin 5} :
    (padStep hN hN2 s).queryCount k ≤ FiniteOracleCircuit.queryCount [s] k := by
  cases s with
  | known U => simp [padStep, FiniteOracleCircuit.queryCount]
  | query j adj w_5 layout_5 =>
      by_cases hjk : j = k
      · subst hjk
        by_cases hj : j = 4 <;> simp [padStep, hj, FiniteOracleCircuit.queryCount]
      · by_cases hj : j = 4 <;> simp [padStep, hj, hjk, FiniteOracleCircuit.queryCount]
  | controlledQuery j _ adj w_5 layout_5 =>
      by_cases hjk : j = k
      · subst hjk
        by_cases hj : j = 4 <;> simp [padStep, hj, FiniteOracleCircuit.queryCount]
      · by_cases hj : j = 4 <;> simp [padStep, hj, hjk, FiniteOracleCircuit.queryCount]

private lemma padCircuit_matrixQueries_le {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5)) :
    matrixQueries (padCircuit hN hN2 c_5) ≤ matrixQueries c_5 := by
  have hqc : ∀ k : Fin 5, (padCircuit hN hN2 c_5).queryCount k ≤ c_5.queryCount k := by
    intro k
    unfold padCircuit
    rw [circuit_queryCount_append, circuit_queryCount_append]
    have hinit : FiniteOracleCircuit.queryCount
        ([FiniteOracleStep.known (allowControl := fun _ => true)
          ⟨permMat (initEquiv (b := b) (a_5 := a_5) hN2), permMat_mem_unitaryGroup _⟩] :
          FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5)) k = 0 := by
      simp [FiniteOracleCircuit.queryCount]
    rw [hinit, add_zero, zero_add]
    induction c_5 with
    | nil => rfl
    | cons s cs ih =>
        simp only [List.flatMap_cons, circuit_queryCount_append]
        have hstep := padStep_queryCount hN hN2 s (k := k)
        have hcons : FiniteOracleCircuit.queryCount (s :: cs) k =
            FiniteOracleCircuit.queryCount [s] k + FiniteOracleCircuit.queryCount cs k := by
          simp [FiniteOracleCircuit.queryCount, List.countP_cons]; omega
        rw [hcons]
        exact Nat.add_le_add hstep ih
  unfold matrixQueries
  have h0 := hqc 0
  have h1 := hqc 1
  have h2 := hqc 2
  have h3 := hqc 3
  omega

private lemma padCircuit_steps_oracleUnitary {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5))
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (hO03 : ∀ k : Fin 5, k ≠ 4 → O k ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w k) ℂ) :
    ∀ s ∈ padCircuit hN hN2 c_5, stepOracleUnitary O s := by
  intro s hs
  unfold padCircuit at hs
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hs
  rcases hs with (rfl | ⟨s0, _, hs_in⟩) | rfl
  · trivial
  · cases s0 with
    | known U =>
        simp only [padStep, List.mem_singleton] at hs_in
        subst hs_in; trivial
    | query k adj w_5 layout_5 =>
        dsimp only [padStep] at hs_in
        split_ifs at hs_in with hk
        · simp at hs_in
        · simp only [List.mem_singleton] at hs_in
          subst hs_in
          exact hO03 k hk
    | controlledQuery k _ adj w_5 layout_5 =>
        dsimp only [padStep] at hs_in
        split_ifs at hs_in with hk
        · simp at hs_in
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_in
          rcases hs_in with rfl | rfl | rfl
          · trivial
          · exact hO03 k hk
          · trivial
  · trivial

private lemma padStep_mulVec_false {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5))
    (q5 : Qubits a_5) (qr : Qubits (2 * Nat.clog 2 N + b)) (sb : Fin (NBlock N)) :
    (padStep hN hN2 s).unitary O *ᵥ eb ((eM N b a_5).symm ((false, false), (q5, qr, sb))) =
      eb ((eM N b a_5).symm ((false, false), (q5, qr, sb))) := by
  cases s with
  | known U =>
      simp only [padStep, circuit_unitary_single]
      ext y
      rw [mulVec_eb, eb_apply]
      dsimp only [FiniteOracleStep.mat]
      rw [padKnownMat_apply]
      simp only [Equiv.apply_symm_apply]
      by_cases hy : y = (eM N b a_5).symm ((false, false), (q5, qr, sb))
      · subst hy
        simp only [Equiv.apply_symm_apply, ↓reduceIte]
        cases decomp N hN2 sb <;> simp
      · simp only [hy, Ne.symm hy, ↓reduceIte]
        have hne : eM N b a_5 y ≠ ((false, false), (q5, qr, sb)) := fun h =>
          hy ((eM N b a_5).injective (by rw [h, Equiv.apply_symm_apply]))
        cases hsb : decomp N hN2 sb with
        | inl xp =>
            cases hy_d : decomp N hN2 (eM N b a_5 y).2.2.2 with
            | inl yp =>
                by_cases hkey : (eM N b a_5 y).1 = (false, false) ∧ (eM N b a_5 y).2.2.1 = qr
                · simp only [hkey, hkey.1, and_self, ↓reduceIte, Bool.false_eq_true]
                  have hne_i5 : ((eM N b a_5 y).2.1, yp) ≠ (q5, xp) := by
                    intro h
                    apply hne
                    have hq5 : (eM N b a_5 y).2.1 = q5 := congrArg Prod.fst h
                    have hxp : yp = xp := congrArg Prod.snd h
                    exact Prod.ext hkey.1 (Prod.ext hq5 (Prod.ext hkey.2
                      ((decomp N hN2).injective (by rw [hy_d, hsb, hxp]))))
                  simp [Matrix.one_apply, hne_i5]
                · simp only [hkey, ↓reduceIte]
            | inr yq => rfl
        | inr r =>
            cases hy_d : decomp N hN2 (eM N b a_5 y).2.2.2 with
            | inl yp => rfl
            | inr yr =>
                have hne' : ¬ ((eM N b a_5 y).1 = (false, false) ∧ (eM N b a_5 y).2.1 = q5 ∧
                    (eM N b a_5 y).2.2.1 = qr ∧ yr = r) := by
                  intro h
                  apply hne
                  apply Prod.ext h.1
                  apply Prod.ext h.2.1
                  apply Prod.ext h.2.2.1
                  apply (decomp N hN2).injective
                  rw [hy_d, hsb, h.2.2.2]
                simp [hne']
  | query k adj w_5 layout_5 =>
      dsimp only [padStep]
      split_ifs with hk
      · simp [circuit_unitary_nil]
      · simp only [circuit_unitary_single]
        exact controlledQuery_mulVec_eb_false O k rfl adj _ (padQueryLayout hN hN2 hk w_5 layout_5)
          (by simp [padQueryLayout, eMFlag])
  | controlledQuery k _ adj w_5 layout_5 =>
      dsimp only [padStep]
      split_ifs with hk
      · simp [circuit_unitary_nil]
      · have hk_mat : (FiniteOracleStep.known (allowControl := fun _ => true)
            ⟨permMat (padCtlTof (N := N) (b := b) (a_5 := a_5) hN2 (fun i5 => (layout_5 i5).1)),
              permMat_mem_unitaryGroup _⟩).mat O =
            permMat (padCtlTof (N := N) (b := b) (a_5 := a_5) hN2 (fun i5 => (layout_5 i5).1)) := rfl
        rw [circuit_mulVec_three, hk_mat]
        have htof : padCtlTof hN2 (fun i5 => (layout_5 i5).1)
            ((eM N b a_5).symm ((false, false), (q5, qr, sb))) =
            (eM N b a_5).symm ((false, false), (q5, qr, sb)) := by
          unfold padCtlTof
          simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
          dsimp only [padCtlTofInner, Equiv.coe_fn_mk]
          split <;> simp
        rw [permMat_mulVec_eb, htof,
          controlledQuery_mulVec_eb_false O k rfl adj _ (padCtlLayout hN hN2 hk w_5 layout_5)
            (by simp [padCtlLayout, eMTof]),
          permMat_mulVec_eb, htof]

private lemma decompOrDefault_symm_inl {N : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (z : Fin N × Fin N ⊕ Fin N) :
    decompOrDefault hN hN2 ((decomp N hN2).symm (Sum.inl z)) = z :=
  decompOrDefault_inl hN hN2 (by simp)

private lemma padStep_mulVec_lift_known {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (U : Matrix.unitaryGroup (I5 N a_5) ℂ)
    (qr : Qubits (2 * Nat.clog 2 N + b)) (i5 : I5 N a_5) :
    (padStep hN hN2 (.known U)).unitary O *ᵥ eb (liftState hN2 true false qr i5) =
      ∑ j5 : I5 N a_5, (FiniteOracleStep.known (allowControl := fun _ => true) U).mat O j5 i5 •
        eb (liftState hN2 true false qr j5) := by
  simp only [padStep, circuit_unitary_single, FiniteOracleStep.mat]
  ext y
  rw [mulVec_eb, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  rw [padKnownMat_apply]
  have hx_eM : eM N b a_5 (liftState hN2 true false qr i5) =
      ((true, false), (i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2))) := by
    simp [liftState]
  rw [hx_eM]
  simp only [Equiv.apply_symm_apply]
  cases hy_d : decomp N hN2 (eM N b a_5 y).2.2.2 with
  | inl yp =>
      by_cases hkey : (eM N b a_5 y).1 = (true, false) ∧ (eM N b a_5 y).2.2.1 = qr
      · simp only [hkey, and_self, ↓reduceIte]
        have hy_eq : y = liftState hN2 true false qr ((eM N b a_5 y).2.1, yp) := by
          apply (eM N b a_5).injective
          simp only [liftState, Equiv.apply_symm_apply]
          exact Prod.ext hkey.1 (Prod.ext rfl (Prod.ext hkey.2 ((decomp N hN2).injective (by simp [hy_d]))))
        rw [hy_eq, Finset.sum_eq_single ((eM N b a_5 y).2.1, yp)]
        · simp [liftState]
        · intro j5 _ hj5
          have hne : liftState hN2 true false qr ((eM N b a_5 y).2.1, yp) ≠
              liftState hN2 true false qr j5 := by
            intro h
            apply hj5
            have h1 := congrArg (fun z => ((eM N b a_5 z).2.1, decomp N hN2 (eM N b a_5 z).2.2.2)) h
            simp [liftState] at h1
            exact Prod.ext h1.1.symm h1.2.symm
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · simp only [hkey, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j5 _ => ?_
        have hne : y ≠ liftState hN2 true false qr j5 := by
          intro h
          apply hkey
          have := congrArg (eM N b a_5) h
          simp [liftState] at this
          exact ⟨congrArg Prod.fst this, congrArg (fun z => z.2.2.1) this⟩
        simp [hne]
  | inr yr =>
      symm
      refine Finset.sum_eq_zero fun j5 _ => ?_
      have hne : y ≠ liftState hN2 true false qr j5 := by
        intro h
        have := congrArg (fun z => decomp N hN2 (eM N b a_5 z).2.2.2) h
        rw [hy_d] at this
        simp [liftState] at this
      simp [hne]

private lemma padStep_mulVec_lift_query {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    {k : Fin 5} (hk : k ≠ 4) (adj : Bool) (w_5 : ℕ)
    (layout_5 : I5 N a_5 ≃ OptimalQLSP.OracleRegisters N b w k × Fin w_5)
    (qr : Qubits (2 * Nat.clog 2 N + b)) (i5 : I5 N a_5) :
    (padStep hN hN2 (.query k adj w_5 layout_5)).unitary O *ᵥ eb (liftState hN2 true false qr i5) =
      ∑ j5 : I5 N a_5, (FiniteOracleStep.query (allowControl := fun _ => true) k adj w_5 layout_5).mat O j5 i5 •
        eb (liftState hN2 true false qr j5) := by
  simp only [padStep, dif_neg hk, circuit_unitary_single]
  set layM := padQueryLayout hN hN2 hk w_5 layout_5
  have hlay_x : (layM (liftState hN2 true false qr i5)).1 = true := by
    simp [layM, padQueryLayout, eMFlag, liftState]
  rw [controlledQuery_mulVec_eb_true O k rfl adj _ layM hlay_x]
  have hw : w_5 * (2 * 2 ^ (2 * Nat.clog 2 N + b)) ≤
      2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N := by
    have h1 : Fintype.card (OptimalQLSP.OracleRegisters N b w k) * (w_5 * (2 * 2 ^ (2 * Nat.clog 2 N + b))) ≤
        Fintype.card (OptimalQLSP.OracleRegisters N b w k) *
          (2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N) := by
      rw [← padCard_S hk]
      have h5 : Fintype.card (I5 N a_5) = Fintype.card (OptimalQLSP.OracleRegisters N b w k) * w_5 := by
        rw [Fintype.card_congr layout_5, Fintype.card_prod, Fintype.card_fin]
      have hI5 : Fintype.card (I5 N a_5) ≤ 2 ^ a_5 * NBlock N := by
        simp only [I5, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_sum,
          Fintype.card_fin, NBlock]
        have hcard_decomp := Fintype.card_congr (decomp N hN2)
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard_decomp
        nlinarith [Nat.two_pow_pos a_5]
      calc Fintype.card (OptimalQLSP.OracleRegisters N b w k) * (w_5 * (2 * 2 ^ (2 * Nat.clog 2 N + b)))
          = (2 * 2 ^ (2 * Nat.clog 2 N + b)) * Fintype.card (I5 N a_5) := by rw [h5]; ring
        _ ≤ 2 * (2 ^ a_5 * (2 ^ (2 * Nat.clog 2 N + b) * NBlock N)) := by
            nlinarith [Nat.two_pow_pos (2 * Nat.clog 2 N + b)]
        _ = Fintype.card (SM N b a_5) := by
            simp [SM, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_left h1 Fintype.card_pos
  have hxS : eMFlag N b a_5 (liftState hN2 true false qr i5) =
      (true, (false, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2))) := by
    simp [eMFlag, liftState]
  have hP : padQueryPred hN2 (false, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)) := by
    simp [padQueryPred]
  have hlay_eval : layM (liftState hN2 true false qr i5) =
      (true, ((padQueryE1 hN hN2 w_5 layout_5 ⟨(false, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).1,
        idxInl hw (padQueryE1 hN hN2 w_5 layout_5 ⟨(false, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).2)) := by
    dsimp only [layM, padQueryLayout]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      hxS, extendSubEquiv_apply_pos _ _ _ _ _ hw hP]
  have hfst : (layM (liftState hN2 true false qr i5)).2.1 = (layout_5 i5).1 := by
    rw [hlay_eval]
    simp [padQueryE1, padQuerySub, decompOrDefault_symm_inl hN hN2]
  have hsymm : ∀ j' : OptimalQLSP.OracleRegisters N b w k,
      layM.symm (true, (j', (layM (liftState hN2 true false qr i5)).2.2)) =
        liftState hN2 true false qr (layout_5.symm (j', (layout_5 i5).2)) := fun j' => by
    rw [hlay_eval]
    apply (eMFlag N b a_5).injective
    dsimp only [layM, padQueryLayout]
    simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, extendSubEquiv_symm_inl _ _ _ _ _ hw]
    have hsnd_e1 : ((padQueryE1 hN hN2 w_5 layout_5 ⟨(false, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).2) =
        ((Equiv.prodCongr (Equiv.refl (Fin w_5))
          ((Equiv.prodCongr finTwoEquiv.symm (bitsEquivFin (2 * Nat.clog 2 N + b))).trans finProdFinEquiv)).trans
          finProdFinEquiv) ((layout_5 i5).2, (false, qr)) := by
      simp [padQueryE1, padQuerySub, decompOrDefault_symm_inl hN hN2]
    have h_e1_symm : (padQueryE1 hN hN2 w_5 layout_5).symm
        (j', (padQueryE1 hN hN2 w_5 layout_5 ⟨(false, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).2) =
        ⟨(false, (layout_5.symm (j', (layout_5 i5).2)).1, qr,
          (decomp N hN2).symm (Sum.inl (layout_5.symm (j', (layout_5 i5).2)).2)), by simp [padQueryPred]⟩ := by
      apply (padQueryE1 hN hN2 w_5 layout_5).injective
      rw [Equiv.apply_symm_apply, hsnd_e1]
      simp [padQueryE1, padQuerySub, decompOrDefault_symm_inl hN hN2]
    rw [h_e1_symm]
    simp [eMFlag, liftState]
  rw [hfst]
  simp_rw [hsymm]
  symm
  exact sum_mulVec_eb_comp (FiniteOracleStep.mat O (.query k adj w_5 layout_5)) i5
    (liftState hN2 true false qr)
    (fun j' => layout_5.symm (j', (layout_5 i5).2))
    (fun j' => (if adj then star (O k) else O k) j' (layout_5 i5).1)
    (query_mulVec_eb O k adj w_5 layout_5 i5)

private lemma padStep_mulVec_lift_controlledQuery {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    {k : Fin 5} (hk : true = true) (hk4 : k ≠ 4) (adj : Bool) (w_5 : ℕ)
    (layout_5 : I5 N a_5 ≃ Bool × (OptimalQLSP.OracleRegisters N b w k × Fin w_5))
    (qr : Qubits (2 * Nat.clog 2 N + b)) (i5 : I5 N a_5) :
    (padStep hN hN2 (.controlledQuery k hk adj w_5 layout_5)).unitary O *ᵥ eb (liftState hN2 true false qr i5) =
      ∑ j5 : I5 N a_5, (FiniteOracleStep.controlledQuery (allowControl := fun _ => true) k hk adj w_5 layout_5).mat O j5 i5 •
        eb (liftState hN2 true false qr j5) := by
  have hk_mat : (FiniteOracleStep.known (allowControl := fun _ => true)
      ⟨permMat (padCtlTof (N := N) (b := b) (a_5 := a_5) hN2 (fun i5 => (layout_5 i5).1)),
        permMat_mem_unitaryGroup _⟩).mat O =
      permMat (padCtlTof (N := N) (b := b) (a_5 := a_5) hN2 (fun i5 => (layout_5 i5).1)) := rfl
  simp only [padStep, dif_neg hk4]
  rw [circuit_mulVec_three, hk_mat]
  set tof := padCtlTof (N := N) (b := b) (a_5 := a_5) hN2 (fun i5 => (layout_5 i5).1)
  set layM := padCtlLayout hN hN2 hk4 w_5 layout_5
  by_cases hbx : (layout_5 i5).1 = true
  · have htof1 : tof (liftState hN2 true false qr i5) = liftState hN2 true true qr i5 := by
      apply (eM N b a_5).injective
      simp [tof, padCtlTof, padCtlTofInner, liftState, hbx]
    rw [permMat_mulVec_eb, htof1]
    have hlay_x : (layM (liftState hN2 true true qr i5)).1 = true := by
      simp [layM, padCtlLayout, eMTof, liftState]
    rw [controlledQuery_mulVec_eb_true O k rfl adj _ layM hlay_x, Matrix.mulVec_sum]
    have hw : w_5 * 2 ^ (2 * Nat.clog 2 N + b) ≤
        2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N := by
      have h1 : Fintype.card (OptimalQLSP.OracleRegisters N b w k) * (w_5 * 2 ^ (2 * Nat.clog 2 N + b)) ≤
          Fintype.card (OptimalQLSP.OracleRegisters N b w k) *
            (2 ^ (1 + a_5 + (2 * Nat.clog 2 N + b) - OptimalQLSP.oracleWidths N b w k) * NBlock N) := by
        rw [← padCard_S hk4]
        have h5 : Fintype.card (I5 N a_5) = 2 * (Fintype.card (OptimalQLSP.OracleRegisters N b w k) * w_5) := by
          rw [Fintype.card_congr layout_5, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin]
        have hI5 : Fintype.card (I5 N a_5) ≤ 2 ^ a_5 * NBlock N := by
          simp only [I5, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_sum,
            Fintype.card_fin, NBlock]
          have hcard_decomp := Fintype.card_congr (decomp N hN2)
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard_decomp
          nlinarith [Nat.two_pow_pos a_5]
        calc Fintype.card (OptimalQLSP.OracleRegisters N b w k) * (w_5 * 2 ^ (2 * Nat.clog 2 N + b))
            = 2 ^ (2 * Nat.clog 2 N + b) * (Fintype.card (OptimalQLSP.OracleRegisters N b w k) * w_5) := by ring
          _ ≤ 2 ^ (2 * Nat.clog 2 N + b) * Fintype.card (I5 N a_5) := by
              exact Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * (2 ^ a_5 * (2 ^ (2 * Nat.clog 2 N + b) * NBlock N)) := by
              nlinarith [Nat.two_pow_pos (2 * Nat.clog 2 N + b)]
          _ = Fintype.card (SM N b a_5) := by
              simp [SM, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.le_of_mul_le_mul_left h1 Fintype.card_pos
    have hxS : eMTof N b a_5 (liftState hN2 true true qr i5) =
        (true, (true, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2))) := by
      simp [eMTof, liftState]
    have hP : padCtlPred hN2 layout_5 (true, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)) :=
      ⟨rfl, i5.2, by simp, hbx⟩
    have hlay_eval : layM (liftState hN2 true true qr i5) =
        (true, ((padCtlE1 hN hN2 w_5 layout_5 ⟨(true, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).1,
          idxInl hw (padCtlE1 hN hN2 w_5 layout_5 ⟨(true, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).2)) := by
      dsimp only [layM, padCtlLayout]
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        hxS, extendSubEquiv_apply_pos _ _ _ _ _ hw hP]
    have hfst : (layM (liftState hN2 true true qr i5)).2.1 = (layout_5 i5).2.1 := by
      rw [hlay_eval]
      simp [padCtlE1, padCtlSub, decompOrDefault_symm_inl hN hN2]
    have hsymm : ∀ j' : OptimalQLSP.OracleRegisters N b w k,
        layM.symm (true, (j', (layM (liftState hN2 true true qr i5)).2.2)) =
          liftState hN2 true true qr (layout_5.symm (true, (j', (layout_5 i5).2.2))) := fun j' => by
      rw [hlay_eval]
      apply (eMTof N b a_5).injective
      dsimp only [layM, padCtlLayout]
      simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, extendSubEquiv_symm_inl _ _ _ _ _ hw]
      have hsnd_e1 : (padCtlE1 hN hN2 w_5 layout_5 ⟨(true, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).2 =
          ((Equiv.prodCongr (Equiv.refl (Fin w_5)) (bitsEquivFin (2 * Nat.clog 2 N + b))).trans finProdFinEquiv)
            ((layout_5 i5).2.2, qr) := by
        simp [padCtlE1, padCtlSub, decompOrDefault_symm_inl hN hN2]
      have h_e1_symm : (padCtlE1 hN hN2 w_5 layout_5).symm
          (j', (padCtlE1 hN hN2 w_5 layout_5 ⟨(true, i5.1, qr, (decomp N hN2).symm (Sum.inl i5.2)), hP⟩).2) =
          ⟨(true, (layout_5.symm (true, (j', (layout_5 i5).2.2))).1, qr,
            (decomp N hN2).symm (Sum.inl (layout_5.symm (true, (j', (layout_5 i5).2.2))).2)),
            ⟨rfl, (layout_5.symm (true, (j', (layout_5 i5).2.2))).2, by simp, by simp⟩⟩ := by
        apply (padCtlE1 hN hN2 w_5 layout_5).injective
        rw [Equiv.apply_symm_apply, hsnd_e1]
        simp [padCtlE1, padCtlSub, decompOrDefault_symm_inl hN hN2]
      rw [h_e1_symm]
      simp [eMTof, liftState]
    rw [hfst]
    simp_rw [hsymm]
    have hsum1 : (∑ x : OptimalQLSP.OracleRegisters N b w k,
        permMat tof *ᵥ ((if adj then star (O k) else O k) x (layout_5 i5).2.1 •
          eb (liftState hN2 true true qr (layout_5.symm (true, (x, (layout_5 i5).2.2)))))) =
        ∑ x : OptimalQLSP.OracleRegisters N b w k,
          (if adj then star (O k) else O k) x (layout_5 i5).2.1 •
            eb (liftState hN2 true false qr (layout_5.symm (true, (x, (layout_5 i5).2.2)))) := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Matrix.mulVec_smul, permMat_mulVec_eb]
      have htof2 : tof (liftState hN2 true true qr (layout_5.symm (true, (j', (layout_5 i5).2.2)))) =
          liftState hN2 true false qr (layout_5.symm (true, (j', (layout_5 i5).2.2))) := by
        apply (eM N b a_5).injective
        simp [tof, padCtlTof, padCtlTofInner, liftState]
      rw [htof2]
    rw [hsum1]
    symm
    exact sum_mulVec_eb_comp (FiniteOracleStep.mat O (.controlledQuery k hk adj w_5 layout_5)) i5
      (liftState hN2 true false qr)
      (fun j' => layout_5.symm (true, (j', (layout_5 i5).2.2)))
      (fun j' => (if adj then star (O k) else O k) j' (layout_5 i5).2.1)
      (controlledQuery_mulVec_eb_true O k hk adj w_5 layout_5 hbx)
  · have hbf : (layout_5 i5).1 = false := Bool.eq_false_iff.mpr hbx
    have htof1 : tof (liftState hN2 true false qr i5) = liftState hN2 true false qr i5 := by
      apply (eM N b a_5).injective
      simp [tof, padCtlTof, padCtlTofInner, liftState, hbf]
    rw [permMat_mulVec_eb, htof1,
      controlledQuery_mulVec_eb_false O k rfl adj _ layM (by simp [layM, padCtlLayout, eMTof, liftState]),
      permMat_mulVec_eb, htof1]
    symm
    have hstep := controlledQuery_mulVec_eb_false (ctl := fun _ => true) O k hk adj w_5 layout_5 hbf
    calc ∑ y : I5 N a_5, (FiniteOracleStep.controlledQuery k hk adj w_5 layout_5).mat O y i5 •
          eb (liftState hN2 true false qr y)
        = ∑ y : I5 N a_5, (if y = i5 then (1 : ℂ) else 0) • eb (liftState hN2 true false qr y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hy := congrFun hstep y
            rw [mulVec_eb, eb_apply] at hy
            rw [hy]
      _ = eb (liftState hN2 true false qr i5) := by
            rw [Finset.sum_eq_single i5]
            · simp
            · intro y _ hy; simp [hy]
            · intro hx'; exact False.elim (hx' (Finset.mem_univ _))

private lemma padStep_mulVec_lift {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (s : FiniteOracleStep (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5))
    (hs4 : match s with | .known _ => True | .query k _ _ _ => k ≠ 4 | .controlledQuery k _ _ _ _ => k ≠ 4)
    (qr : Qubits (2 * Nat.clog 2 N + b)) (i5 : I5 N a_5) :
    (padStep hN hN2 s).unitary O *ᵥ eb (liftState hN2 true false qr i5) =
      ∑ j5 : I5 N a_5, s.mat O j5 i5 • eb (liftState hN2 true false qr j5) := by
  cases s with
  | known U => exact padStep_mulVec_lift_known hN hN2 O U qr i5
  | query k adj w_5 layout_5 => exact padStep_mulVec_lift_query hN hN2 O hs4 adj w_5 layout_5 qr i5
  | controlledQuery k hk adj w_5 layout_5 =>
      exact padStep_mulVec_lift_controlledQuery hN hN2 O hk hs4 adj w_5 layout_5 qr i5

private lemma padCircuit_isBlockEncoding {N b w a_5 : ℕ} (hN : 0 < N) (hN2 : N ≤ 2 ^ Nat.clog 2 N)
    (c_5 : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (I5 N a_5))
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (hO03 : ∀ k : Fin 5, k ≠ 4 → O k ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (hc5_no4 : ∀ s ∈ c_5, match s with
      | .known _ => True
      | .query k _ _ _ => k ≠ 4
      | .controlledQuery k _ _ _ _ => k ≠ 4)
    {M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ}
    (hBE5 : IsBlockEncoding (zeroAnc a_5) (c_5.unitary O) 1 0 M) :
    IsBlockEncoding (zeroAnc (AM N b a_5)) ((padCircuit hN hN2 c_5).unitary O) 1 0 (padMat hN2 M) := by
  refine ⟨circuit_unitary_mem_unitaryGroup _ (padCircuit_steps_oracleUnitary hN hN2 c_5 hO03), ?_⟩
  have hmid_false : ∀ (q5 : Qubits a_5) (qr : Qubits (2 * Nat.clog 2 N + b)) (sb : Fin (NBlock N)),
      FiniteOracleCircuit.unitary (c_5.flatMap (padStep hN hN2)) O *ᵥ
        eb ((eM N b a_5).symm ((false, false), (q5, qr, sb))) =
      eb ((eM N b a_5).symm ((false, false), (q5, qr, sb))) := by
    clear hBE5
    intro q5 qr sb
    induction c_5 with
    | nil => simp [circuit_unitary_nil]
    | cons s cs ih =>
        simp only [List.flatMap_cons, circuit_mulVec_append]
        rw [padStep_mulVec_false, ih (fun s' hs' => hc5_no4 s' (by simp [hs']))]
  have hmid_lift : ∀ (qr : Qubits (2 * Nat.clog 2 N + b)) (i5 : I5 N a_5),
      FiniteOracleCircuit.unitary (c_5.flatMap (padStep hN hN2)) O *ᵥ eb (liftState hN2 true false qr i5) =
      ∑ j5 : I5 N a_5, c_5.unitary O j5 i5 • eb (liftState hN2 true false qr j5) := by
    clear hBE5 hmid_false
    intro qr i5
    induction c_5 generalizing i5 with
    | nil =>
        simp only [List.flatMap_nil, circuit_unitary_nil, Matrix.one_mulVec, Matrix.one_apply]
        symm
        rw [Finset.sum_eq_single i5]
        · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact False.elim (hx (Finset.mem_univ _))
    | cons s cs ih =>
        simp only [List.flatMap_cons, circuit_mulVec_append]
        rw [padStep_mulVec_lift hN hN2 O s (hc5_no4 s (by simp)) qr i5, Matrix.mulVec_sum]
        have ih' := ih (fun s' hs' => hc5_no4 s' (by simp [hs']))
        have hstep1 : (∑ x : I5 N a_5, FiniteOracleCircuit.unitary (List.flatMap (padStep hN hN2) cs) O *ᵥ
              (FiniteOracleStep.mat O s x i5 • eb (liftState hN2 true false qr x))) =
            ∑ x : I5 N a_5, ∑ j5 : I5 N a_5,
              (FiniteOracleStep.mat O s x i5 * FiniteOracleCircuit.unitary cs O j5 x) •
                eb (liftState hN2 true false qr j5) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mulVec_smul, ih', Finset.smul_sum]
          refine Finset.sum_congr rfl fun j5 _ => ?_
          rw [smul_smul]
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j5 _ => ?_
        rw [circuit_unitary_cons, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
  have hM_block : (Matrix.of fun i j : Fin N × Fin N ⊕ Fin N =>
      c_5.unitary O (zeroAnc a_5, i) (zeroAnc a_5, j)) = M := by
    have h0 := hBE5.2
    rw [Complex.ofReal_one, one_smul] at h0
    have hnorm0 : specNorm ((Matrix.of fun i j => c_5.unitary O (zeroAnc a_5, i) (zeroAnc a_5, j)) - M) = 0 :=
      le_antisymm h0 (norm_nonneg _)
    change ‖(Matrix.of fun i j => c_5.unitary O (zeroAnc a_5, i) (zeroAnc a_5, j)) - M‖ = 0 at hnorm0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hblock : (Matrix.of fun sb1 sb2 : Fin (NBlock N) =>
      (padCircuit hN hN2 c_5).unitary O (zeroAnc (AM N b a_5), sb1) (zeroAnc (AM N b a_5), sb2)) =
      padMat hN2 M := by
    ext sb1 sb2
    rw [Matrix.of_apply, ← mulVec_eb ((padCircuit hN hN2 c_5).unitary O)]
    have hstart : (zeroAnc (AM N b a_5), sb2) =
        (eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc (2 * Nat.clog 2 N + b), sb2)) :=
      (eM_symm_zeroAnc N b a_5 sb2).symm
    have hend : (zeroAnc (AM N b a_5), sb1) =
        (eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc (2 * Nat.clog 2 N + b), sb1)) :=
      (eM_symm_zeroAnc N b a_5 sb1).symm
    rw [hstart]
    unfold padCircuit
    rw [circuit_mulVec_append, circuit_mulVec_append, circuit_unitary_single]
    dsimp only [FiniteOracleStep.mat]
    rw [permMat_mulVec_eb]
    cases h2 : decomp N hN2 sb2 with
    | inl x2 =>
        have hinit2 : initEquiv hN2 ((eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc _, sb2))) =
            liftState hN2 true false (zeroAnc (2 * Nat.clog 2 N + b)) (zeroAnc a_5, x2) := by
          have hsb2 : (decomp N hN2).symm (Sum.inl x2) = sb2 :=
            (decomp N hN2).injective (by simp [h2])
          apply (eM N b a_5).injective
          simp [initEquiv, initEquivInner, h2, liftState, hsb2]
        rw [hinit2, hmid_lift, Matrix.mulVec_sum]
        have hsum_end : (∑ j5 : I5 N a_5, permMat (initEquiv hN2) *ᵥ
            (c_5.unitary O j5 (zeroAnc a_5, x2) •
              eb (liftState hN2 true false (zeroAnc (2 * Nat.clog 2 N + b)) j5))) (zeroAnc (AM N b a_5), sb1) =
            padMat hN2 M sb1 sb2 := by
          simp_rw [Matrix.mulVec_smul, permMat_mulVec_eb]
          have hinit_back : ∀ j5 : I5 N a_5,
              initEquiv hN2 (liftState hN2 true false (zeroAnc (2 * Nat.clog 2 N + b)) j5) =
                liftState hN2 false false (zeroAnc (2 * Nat.clog 2 N + b)) j5 := fun j5 => by
            apply (eM N b a_5).injective
            simp [initEquiv, initEquivInner, liftState]
          simp_rw [hinit_back, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply]
          cases h1 : decomp N hN2 sb1 with
          | inl x1 =>
              have hval : padMat hN2 M sb1 sb2 = M x1 x2 := by
                simp [padMat, Matrix.submatrix_apply, h1, h2]
              rw [hval, hend]
              have htarget : (eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc (2 * Nat.clog 2 N + b), sb1)) =
                  liftState hN2 false false (zeroAnc (2 * Nat.clog 2 N + b)) (zeroAnc a_5, x1) := by
                have hsb1 : (decomp N hN2).symm (Sum.inl x1) = sb1 :=
                  (decomp N hN2).injective (by simp [h1])
                apply (eM N b a_5).injective
                simp [liftState, hsb1]
              rw [htarget, Finset.sum_eq_single (zeroAnc a_5, x1)]
              · simp only [↓reduceIte, mul_one]
                have hMentry := congrFun (congrFun hM_block x1) x2
                simpa [Matrix.of_apply] using hMentry
              · intro j5 _ hj5
                have hne : liftState hN2 false false (zeroAnc (2 * Nat.clog 2 N + b)) (zeroAnc a_5, x1) ≠
                    liftState hN2 false false (zeroAnc (2 * Nat.clog 2 N + b)) j5 := by
                  intro h
                  apply hj5
                  have := congrArg (fun z => ((eM N b a_5 z).2.1, decomp N hN2 (eM N b a_5 z).2.2.2)) h
                  simp [liftState] at this
                  exact (Prod.ext this.1 this.2).symm
                simp [hne]
              · intro hx1; exact False.elim (hx1 (Finset.mem_univ _))
          | inr y1 =>
              have hval : padMat hN2 M sb1 sb2 = 0 := by
                simp [padMat, Matrix.submatrix_apply, h1, h2]
              rw [hval]
              refine Finset.sum_eq_zero fun j5 _ => ?_
              have hne : (zeroAnc (AM N b a_5), sb1) ≠
                  liftState hN2 false false (zeroAnc (2 * Nat.clog 2 N + b)) j5 := by
                intro h
                have := congrArg (fun z => decomp N hN2 (eM N b a_5 z).2.2.2) h
                rw [hend, Equiv.apply_symm_apply] at this
                simp [liftState, h1] at this
              simp [hne]
        exact hsum_end
    | inr y2 =>
        have hinit2 : initEquiv hN2 ((eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc _, sb2))) =
            (eM N b a_5).symm ((false, false), (zeroAnc a_5, zeroAnc _, sb2)) := by
          apply (eM N b a_5).injective
          simp [initEquiv, initEquivInner, h2]
        rw [hinit2, hmid_false, permMat_mulVec_eb, hinit2, eb_apply, ← hstart]
        by_cases h12 : sb1 = sb2
        · subst h12
          simp [padMat, Matrix.submatrix_apply, h2]
        · have hne : (zeroAnc (AM N b a_5), sb1) ≠ (zeroAnc (AM N b a_5), sb2) :=
            fun h => h12 (congrArg Prod.snd h)
          rw [if_neg hne]
          cases h1 : decomp N hN2 sb1 with
          | inl x1 => simp [padMat, Matrix.submatrix_apply, h1, h2]
          | inr y1 =>
              have hy12 : y1 ≠ y2 := fun h => h12 ((decomp N hN2).injective (by rw [h1, h2, h]))
              simp [padMat, Matrix.submatrix_apply, h1, h2, hy12]
  rw [hblock, Complex.ofReal_one, one_smul, sub_self]
  change ‖(0 : Matrix (Fin (NBlock N)) (Fin (NBlock N)) ℂ)‖ ≤ 0
  exact le_of_eq norm_zero

/-! ### Section 6: Compiling `c_inv` over `c_pad` (`compileInv`) -/

private abbrev IInv (N a' : ℕ) := Qubits a' × Fin (NBlock N)
private abbrev IFinalMid (N a' : ℕ) := (Bool × Bool) × IInv N a'
private abbrev AFinal (N a' : ℕ) := 2 + (a' + (Nat.clog 2 N + 1))
private abbrev IFinal (N a' : ℕ) := Qubits (AFinal N a') × Fin N

private def copyCtlEquiv {N b a_5 a' : ℕ} {w_step : ℕ}
    (layout_step : IInv N a' ≃ Bool × (IM N b a_5 × Fin w_step)) :
    IFinalMid N a' ≃ IFinalMid N a' where
  toFun p := ((xor p.1.1 (layout_step p.2).1, p.1.2), p.2)
  invFun p := ((xor p.1.1 (layout_step p.2).1, p.1.2), p.2)
  left_inv p := by rcases p with ⟨⟨b0, b1⟩, x⟩; simp [Bool.xor_assoc]
  right_inv p := by rcases p with ⟨⟨b0, b1⟩, x⟩; simp [Bool.xor_assoc]

private def compileQueryEquiv {N b a_5 a' w_step : ℕ}
    (layout_step : IInv N a' ≃ IM N b a_5 × Fin w_step) :
    IFinalMid N a' ≃ ((Bool × Bool) × Fin w_step) × IM N b a_5 where
  toFun p := ((p.1, (layout_step p.2).2), (layout_step p.2).1)
  invFun q := (q.1.1, layout_step.symm (q.2, q.1.2))
  left_inv p := by rcases p with ⟨bb, x⟩; simp
  right_inv q := by rcases q with ⟨⟨bb, r⟩, pm⟩; simp

private def compileCtlEquiv {N b a_5 a' w_step : ℕ}
    (layout_step : IInv N a' ≃ Bool × (IM N b a_5 × Fin w_step)) :
    IFinalMid N a' ≃ (Bool × Fin w_step) × ((Bool × Bool) × IM N b a_5) where
  toFun p :=
    let ls := layout_step p.2
    ((ls.1, ls.2.2), (p.1, ls.2.1))
  invFun q := (q.2.1, layout_step.symm (q.1.1, (q.2.2, q.1.2)))
  left_inv p := by rcases p with ⟨bb, x⟩; simp
  right_inv q := by rcases q with ⟨⟨bst, r⟩, ⟨bb, pm⟩⟩; simp

private def compileInvStep {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5)) :
    FiniteOracleStep (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a') →
      FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IFinalMid N a')
  | .known U =>
      [ .known ⟨Matrix.kronecker (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (U : Matrix (IInv N a') (IInv N a') ℂ),
          one_kronecker_mem_unitaryGroup U.2⟩ ]
  | .query _ adj _ layout_step =>
      let c_inner := if adj then circuitAdj c_pad else c_pad
      liftCircuit (compileQueryEquiv layout_step) c_inner
  | .controlledQuery _ _ adj _ layout_step =>
      let c_inner := if adj then circuitAdj c_pad else c_pad
      let cpy := copyCtlEquiv layout_step
      [ .known ⟨permMat cpy, permMat_mem_unitaryGroup cpy⟩ ] ++
        liftCircuit (compileCtlEquiv layout_step) (controlCircuit c_inner) ++
        [ .known ⟨permMat cpy, permMat_mem_unitaryGroup cpy⟩ ]

private def compileInvMid {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (c_inv : FiniteOracleCircuit (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a')) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IFinalMid N a') :=
  c_inv.flatMap (compileInvStep c_pad)

private def finalEquiv (N a' : ℕ) : IFinal N a' ≃ Unit × IFinalMid N a' where
  toFun p :=
    let q := qubitsAppendEquiv 2 (a' + (Nat.clog 2 N + 1)) p.1
    let r := qubitsAppendEquiv a' (Nat.clog 2 N + 1) q.2
    ((), (bool2Equiv q.1, (r.1, blockEquiv N (r.2, p.2))))
  invFun u :=
    let p := u.2
    let qi := (blockEquiv N).symm p.2.2
    ((qubitsAppendEquiv 2 (a' + (Nat.clog 2 N + 1))).symm
      (bool2Equiv.symm p.1, (qubitsAppendEquiv a' (Nat.clog 2 N + 1)).symm (p.2.1, qi.1)),
     qi.2)
  left_inv p := by rcases p with ⟨q, i⟩; dsimp only; simp
  right_inv u := by rcases u with ⟨⟨⟩, ⟨⟨b0, b1⟩, ⟨q', s⟩⟩⟩; dsimp only; simp

private lemma finalEquiv_zeroAnc (N a' : ℕ) (i : Fin N) :
    finalEquiv N a' (zeroAnc (AFinal N a'), i) =
      ((), ((false, false), (zeroAnc a', blockEquiv N (zeroAnc (Nat.clog 2 N + 1), i)))) := by
  apply Prod.ext rfl
  apply Prod.ext
  · apply Prod.ext <;> rfl
  · apply Prod.ext
    · funext j; rfl
    · exact congrArg (blockEquiv N) (Prod.ext (funext fun _ => rfl) rfl)

private def compileInv {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (c_inv : FiniteOracleCircuit (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a')) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IFinal N a') :=
  liftCircuit (finalEquiv N a') (compileInvMid c_pad c_inv)

private lemma compileInvStep_queryCount {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (s : FiniteOracleStep (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a'))
    (j : Fin 5) :
    (compileInvStep c_pad s).queryCount j =
      FiniteOracleCircuit.queryCount [s] (0 : Fin 1) * c_pad.queryCount j := by
  cases s with
  | known U => simp [compileInvStep, FiniteOracleCircuit.queryCount]
  | query k adj w_step layout_step =>
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp only [compileInvStep, liftCircuit_queryCount]
      cases adj
      · simp [FiniteOracleCircuit.queryCount]
      · simp only [↓reduceIte]; rw [circuitAdj_queryCount]; simp [FiniteOracleCircuit.queryCount]
  | controlledQuery k hk adj w_step layout_step =>
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      simp only [compileInvStep]
      rw [circuit_queryCount_append, circuit_queryCount_append, liftCircuit_queryCount,
        controlCircuit_queryCount]
      have h0 : FiniteOracleCircuit.queryCount
          ([FiniteOracleStep.known (allowControl := fun _ => true)
            ⟨permMat (copyCtlEquiv layout_step), permMat_mem_unitaryGroup _⟩] :
            FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IFinalMid N a')) j = 0 := by
        simp [FiniteOracleCircuit.queryCount]
      rw [h0, add_zero, zero_add]
      cases adj
      · simp [FiniteOracleCircuit.queryCount]
      · simp only [↓reduceIte]; rw [circuitAdj_queryCount]; simp [FiniteOracleCircuit.queryCount]

private lemma compileInv_matrixQueries {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (c_inv : FiniteOracleCircuit (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a')) :
    matrixQueries (compileInv c_pad c_inv) = c_inv.queryCount 0 * matrixQueries c_pad := by
  have hqc : ∀ j : Fin 5, (compileInv c_pad c_inv).queryCount j = c_inv.queryCount 0 * c_pad.queryCount j := by
    intro j
    unfold compileInv
    rw [liftCircuit_queryCount]
    unfold compileInvMid
    induction c_inv with
    | nil => simp [FiniteOracleCircuit.queryCount]
    | cons s cs ih =>
        simp only [List.flatMap_cons]
        rw [circuit_queryCount_append, ih, compileInvStep_queryCount]
        have hcons : FiniteOracleCircuit.queryCount (s :: cs) (0 : Fin 1) =
            FiniteOracleCircuit.queryCount [s] (0 : Fin 1) + FiniteOracleCircuit.queryCount cs (0 : Fin 1) := by
          simp [FiniteOracleCircuit.queryCount, List.countP_cons]; omega
        rw [hcons, Nat.add_mul]
  unfold matrixQueries
  rw [hqc 0, hqc 1, hqc 2, hqc 3]
  ring

private lemma compileInv_steps_oracleUnitary {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (c_inv : FiniteOracleCircuit (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a'))
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (hpad : ∀ s ∈ c_pad, stepOracleUnitary O s) :
    ∀ s ∈ compileInv c_pad c_inv, stepOracleUnitary O s := by
  refine liftCircuit_steps_oracleUnitary (finalEquiv N a') _ ?_
  intro s hs
  unfold compileInvMid at hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨s0, _, hs_in⟩
  cases s0 with
  | known U =>
      simp only [compileInvStep, List.mem_singleton] at hs_in
      subst hs_in; trivial
  | query k adj w_step layout_step =>
      dsimp only [compileInvStep] at hs_in
      refine liftCircuit_steps_oracleUnitary (compileQueryEquiv layout_step) _ ?_ s hs_in
      cases adj
      · exact hpad
      · exact circuitAdj_steps_oracleUnitary c_pad hpad
  | controlledQuery k hk adj w_step layout_step =>
      dsimp only [compileInvStep] at hs_in
      simp only [List.mem_append, List.mem_singleton] at hs_in
      rcases hs_in with (rfl | hs_ctrl) | rfl
      · trivial
      · refine liftCircuit_steps_oracleUnitary (compileCtlEquiv layout_step) _ ?_ s hs_ctrl
        refine controlCircuit_steps_oracleUnitary _ ?_
        cases adj
        · exact hpad
        · exact circuitAdj_steps_oracleUnitary c_pad hpad
      · trivial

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

private lemma compileInvStep_mulVec {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (s : FiniteOracleStep (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a'))
    (p : IInv N a') :
    (compileInvStep c_pad s).unitary O *ᵥ eb ((false, false), p) =
      ∑ q : IInv N a', s.mat (fun _ => c_pad.unitary O) q p • eb ((false, false), q) := by
  let O_pad : (k : Fin 1) → Matrix (BlockSlot (AM N b a_5) (NBlock N) k)
      (BlockSlot (AM N b a_5) (NBlock N) k) ℂ := fun _ => c_pad.unitary O
  cases s with
  | known U =>
      simp only [compileInvStep, circuit_unitary_single, FiniteOracleStep.mat]
      exact one_kronecker_mulVec (U : Matrix (IInv N a') (IInv N a') ℂ) (false, false) p
  | query k adj w_step layout_step =>
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      dsimp only [compileInvStep]
      rw [liftCircuit_unitary]
      ext ⟨bb, q⟩
      rw [mulVec_eb, Finset.sum_apply, Matrix.submatrix_apply, kronecker_apply',
        Matrix.one_apply]
      simp only [compileQueryEquiv, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, eb_apply]
      have hinner : (if adj then circuitAdj c_pad else c_pad).unitary O =
          (if adj then star (O_pad 0) else O_pad 0) := by
        cases adj
        · rfl
        · exact (circuitAdj_unitary c_pad O).trans (Matrix.star_eq_conjTranspose _).symm
      rw [hinner]
      by_cases hbb : bb = (false, false)
      · subst hbb
        rw [Finset.sum_eq_single q]
        · dsimp only [FiniteOracleStep.mat]
          rw [Matrix.submatrix_apply, kronecker_apply', Matrix.one_apply]
          by_cases hw : (layout_step q).2 = (layout_step p).2
          · simp [hw, O_pad]
          · simp [hw]
        · intro q' _ hq'
          have hne : ((false, false), q) ≠ ((false, false), q') := fun h => hq' (congrArg Prod.snd h).symm
          simp [hne]
        · intro hq; exact False.elim (hq (Finset.mem_univ _))
      · simp [hbb]
  | controlledQuery k hk adj w_step layout_step =>
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      dsimp only [compileInvStep]
      rw [circuit_mulVec_append, circuit_mulVec_append, circuit_unitary_single]
      dsimp only [FiniteOracleStep.mat]
      rw [permMat_mulVec_eb]
      set cpy := copyCtlEquiv layout_step
      set e_ctl := compileCtlEquiv layout_step
      set c_inner := if adj then circuitAdj c_pad else c_pad
      have hinner : c_inner.unitary O = (if adj then star (O_pad 0) else O_pad 0) := by
        cases adj
        · rfl
        · exact (circuitAdj_unitary c_pad O).trans (Matrix.star_eq_conjTranspose _).symm
      have hstep1 : cpy ((false, false), p) = (((layout_step p).1, false), p) := by
        simp [cpy, copyCtlEquiv]
      rw [hstep1]
      rw [liftCircuit_unitary]
      have hsub_mul : ∀ (M : Matrix ((Bool × Bool) × IM N b a_5) ((Bool × Bool) × IM N b a_5) ℂ)
          (r : Bool × Fin w_step) (z : (Bool × Bool) × IM N b a_5),
          (Matrix.kronecker (1 : Matrix (Bool × Fin w_step) (Bool × Fin w_step) ℂ) M).submatrix e_ctl e_ctl *ᵥ
            eb (e_ctl.symm (r, z)) =
          ∑ z' : (Bool × Bool) × IM N b a_5, M z' z • eb (e_ctl.symm (r, z')) := by
        intro M r z
        ext y
        rw [mulVec_eb, Finset.sum_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
          kronecker_apply', Matrix.one_apply]
        simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
        by_cases hy1 : (e_ctl y).1 = r
        · rw [if_pos hy1, one_mul, Finset.sum_eq_single (e_ctl y).2]
          · have hy : y = e_ctl.symm (r, (e_ctl y).2) := by
              apply e_ctl.injective; rw [Equiv.apply_symm_apply]; exact Prod.ext hy1 rfl
            simp [← hy]
          · intro z' _ hz'
            have hne : y ≠ e_ctl.symm (r, z') := by
              intro h; apply hz'; have := congrArg (fun u => (e_ctl u).2) h; simpa using this.symm
            simp [hne]
          · intro hz'; exact False.elim (hz' (Finset.mem_univ _))
        · rw [if_neg hy1, zero_mul]
          symm
          refine Finset.sum_eq_zero fun z' _ => ?_
          have hne : y ≠ e_ctl.symm (r, z') := by
            intro h; apply hy1; have := congrArg (fun u => (e_ctl u).1) h; simpa using this
          simp [hne]
      by_cases hbp : (layout_step p).1 = true
      · have hectl_in : (((layout_step p).1, false), p) =
            e_ctl.symm ((true, (layout_step p).2.2), ((true, false), (layout_step p).2.1)) := by
          apply e_ctl.injective
          simp [e_ctl, compileCtlEquiv, hbp]
        rw [hectl_in, hsub_mul]
        have hctrl : (∑ z' : (Bool × Bool) × IM N b a_5,
            (controlCircuit c_inner).unitary O z' ((true, false), (layout_step p).2.1) •
              eb (e_ctl.symm ((true, (layout_step p).2.2), z'))) =
            ∑ pM' : IM N b a_5, c_inner.unitary O pM' (layout_step p).2.1 •
              eb (e_ctl.symm ((true, (layout_step p).2.2), ((true, false), pM'))) := by
          exact sum_mulVec_eb_comp ((controlCircuit c_inner).unitary O) ((true, false), (layout_step p).2.1)
            (fun z' => e_ctl.symm ((true, (layout_step p).2.2), z'))
            (fun pM' => ((true, false), pM'))
            (fun pM' => c_inner.unitary O pM' (layout_step p).2.1)
            (controlCircuit_mulVec_true c_inner O (layout_step p).2.1)
        rw [hctrl, Matrix.mulVec_sum]
        have hsum3 : (∑ pM' : IM N b a_5, permMat cpy *ᵥ (c_inner.unitary O pM' (layout_step p).2.1 •
            eb (e_ctl.symm ((true, (layout_step p).2.2), ((true, false), pM'))))) =
            ∑ pM' : IM N b a_5, c_inner.unitary O pM' (layout_step p).2.1 •
              eb ((false, false), layout_step.symm (true, (pM', (layout_step p).2.2))) := by
          refine Finset.sum_congr rfl fun pM' _ => ?_
          rw [Matrix.mulVec_smul, permMat_mulVec_eb]
          have hlast : cpy (e_ctl.symm ((true, (layout_step p).2.2), ((true, false), pM'))) =
              ((false, false), layout_step.symm (true, (pM', (layout_step p).2.2))) := by
            simp [cpy, copyCtlEquiv, e_ctl, compileCtlEquiv]
          rw [hlast]
        rw [hsum3, hinner]
        symm
        exact sum_mulVec_eb_comp (FiniteOracleStep.mat O_pad (.controlledQuery 0 hk adj w_step layout_step)) p
          (fun q => ((false, false), q))
          (fun pM' => layout_step.symm (true, (pM', (layout_step p).2.2)))
          (fun pM' => (if adj then star (O_pad 0) else O_pad 0) pM' (layout_step p).2.1)
          (controlledQuery_mulVec_eb_true (ctl := fun _ => true) O_pad 0 hk adj w_step layout_step hbp)
      · have hbf : (layout_step p).1 = false := Bool.eq_false_iff.mpr hbp
        have hectl_in : (((layout_step p).1, false), p) =
            e_ctl.symm ((false, (layout_step p).2.2), ((false, false), (layout_step p).2.1)) := by
          apply e_ctl.injective
          simp [e_ctl, compileCtlEquiv, hbf]
        rw [hectl_in, hsub_mul]
        have hctrl : (∑ z' : (Bool × Bool) × IM N b a_5,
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
        symm
        have hstep := controlledQuery_mulVec_eb_false (ctl := fun _ => true) O_pad 0 hk adj w_step layout_step hbf
        calc ∑ q : IInv N a', (FiniteOracleStep.controlledQuery 0 hk adj w_step layout_step).mat O_pad q p •
              eb ((false, false), q)
            = ∑ q : IInv N a', (if q = p then (1 : ℂ) else 0) • eb ((false, false), q) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hq := congrFun hstep q
                rw [mulVec_eb, eb_apply] at hq
                rw [hq]
          _ = eb ((false, false), p) := by
                rw [Finset.sum_eq_single p]
                · simp
                · intro q _ hq; simp [hq]
                · intro hp'; exact False.elim (hp' (Finset.mem_univ _))

private lemma compileInv_entry_eq {N b w a_5 a' : ℕ}
    (c_pad : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (IM N b a_5))
    (c_inv : FiniteOracleCircuit (BlockSlot (AM N b a_5) (NBlock N)) (fun _ => true) (IInv N a'))
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (i j : Fin N) :
    (compileInv c_pad c_inv).unitary O (zeroAnc (AFinal N a'), i) (zeroAnc (AFinal N a'), j) =
      c_inv.unitary (fun _ => c_pad.unitary O)
        (zeroAnc a', blockEquiv N (zeroAnc (Nat.clog 2 N + 1), i))
        (zeroAnc a', blockEquiv N (zeroAnc (Nat.clog 2 N + 1), j)) := by
  have hmid : ∀ p : IInv N a',
      (compileInvMid c_pad c_inv).unitary O *ᵥ eb ((false, false), p) =
        ∑ q : IInv N a', c_inv.unitary (fun _ => c_pad.unitary O) q p • eb ((false, false), q) := by
    intro p
    induction c_inv generalizing p with
    | nil =>
        simp only [compileInvMid, List.flatMap_nil, circuit_unitary_nil, Matrix.one_mulVec,
          Matrix.one_apply]
        symm
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [hq]
        · intro hp; exact False.elim (hp (Finset.mem_univ _))
    | cons s cs ih =>
        simp only [compileInvMid, List.flatMap_cons, circuit_mulVec_append] at ih ⊢
        rw [compileInvStep_mulVec, Matrix.mulVec_sum]
        simp_rw [Matrix.mulVec_smul, ih, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [circuit_unitary_cons, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_smul, mul_comm]
  unfold compileInv
  rw [liftCircuit_unitary, Matrix.submatrix_apply, finalEquiv_zeroAnc, finalEquiv_zeroAnc,
    kronecker_apply', Matrix.one_apply, if_pos rfl, one_mul,
    ← mulVec_eb ((compileInvMid c_pad c_inv).unitary O), hmid, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, eb_apply]
  rw [Finset.sum_eq_single (zeroAnc a', blockEquiv N (zeroAnc (Nat.clog 2 N + 1), i))]
  · simp
  · intro q _ hq
    have hne : ((false, false), (zeroAnc a', blockEquiv N (zeroAnc (Nat.clog 2 N + 1), i))) ≠
        ((false, false), q) := fun h => hq (congrArg Prod.snd h).symm
    simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

end Lemma14Proof

open scoped Matrix ComplexConjugate ENNReal ComplexOrder in
open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution (kappa : ℝ) (hkappa : 1 ≤ kappa) :
    ∃ C : ℝ, 0 < C ∧ ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ C ∧
      ∀ (N s b w : ℕ) (decode : Qubits b → ℂ) (eta : ℝ), 0 < N → 1 ≤ s → s ≤ N →
        0 < eta → eta < 1 / 2 →
        ∃ (a : ℕ) (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
            (Qubits a × Fin N)),
          (matrixQueries c : ℝ) ≤ C * Real.sqrt s * Real.log (2 / eta) ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ)
            (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
              (OptimalQLSP.OracleRegisters N b w k) ℂ),
            IsUnit A → A.IsHermitian → IsSparse A s → specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
            LinearSystemAccess.IsTwoSidedSparseAccess A s decode (O 0) (O 2) (O 1) (O 3) →
            IsBlockEncoding (zeroAnc a) (c.unitary O) alpha eta A⁻¹ := by
  obtain ⟨C_5, h_thm5⟩ := QAlgorithms.OptimalQLSPPaper.theorem_5
  obtain ⟨C_bi, hC_bi, h_bi⟩ := QAlgorithms.OptimalQLSPPaper.block_inversion
  let alpha : ℝ := (20 * kappa) / 3
  let C : ℝ := max alpha (5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1) + 1)
  have halpha_pos : 0 < alpha := by dsimp [alpha]; linarith
  have halpha_le_C : alpha ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le halpha_pos halpha_le_C
  refine ⟨C, hC_pos, alpha, halpha_pos, halpha_le_C, ?_⟩
  intro N s b w decode eta hN hs1 hsN heta_pos heta_half
  have hN2 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  obtain ⟨a_5, c_5, hq5, h5⟩ := h_thm5 N s b w decode hN hs1 hsN
  let B : ℝ := 5 * kappa * Real.sqrt s
  let delta : ℝ := 3 * eta / (20 * kappa)
  have hs_real : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsqrt_ge1 : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs_real
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    nlinarith
  have hdelta_pos : 0 < delta := by dsimp [delta]; positivity
  have hdelta_half : delta < 1 / 2 := by
    dsimp [delta]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨a', c_inv, hq_bi, h_inv⟩ :=
    h_bi (Lemma14Proof.AM N b a_5) (Lemma14Proof.NBlock N) B delta hB_ge1 hdelta_pos hdelta_half
  let c_pad := Lemma14Proof.padCircuit hN hN2 c_5
  let c := Lemma14Proof.compileInv c_pad c_inv
  refine ⟨Lemma14Proof.AFinal N a', c, ?_, ?_⟩
  · have hq_pad : matrixQueries c_pad ≤ C_5 :=
      le_trans (Lemma14Proof.padCircuit_matrixQueries_le hN hN2 c_5) hq5
    have hq_c : matrixQueries c = c_inv.queryCount 0 * matrixQueries c_pad :=
      Lemma14Proof.compileInv_matrixQueries c_pad c_inv
    have hq_c_real : (matrixQueries c : ℝ) ≤ (c_inv.queryCount 0 : ℝ) * (C_5 : ℝ) := by
      rw [hq_c]
      exact_mod_cast Nat.mul_le_mul_left (c_inv.queryCount 0) hq_pad
    have h_2_delta : 2 / delta = (20 * kappa / 3) * (2 / eta) := by
      dsimp [delta]
      field_simp [heta_pos.ne', show kappa ≠ 0 by linarith]
    have h_log_eq : Real.log (2 / delta) = Real.log (20 * kappa / 3) + Real.log (2 / eta) := by
      rw [h_2_delta, Real.log_mul (by linarith) (div_pos (by norm_num) heta_pos).ne']
    have h_log_kappa_pos : 0 < Real.log (20 * kappa / 3) :=
      Real.log_pos (by linarith)
    have h_eta_4 : (4 : ℝ) < 2 / eta := by
      rw [lt_div_iff₀ heta_pos]
      linarith
    have h_exp1_lt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h_log_eta_gt1 : 1 < Real.log (2 / eta) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (2 / eta) := Real.log_lt_log (Real.exp_pos 1) (lt_trans h_exp1_lt4 h_eta_4)
    have h_log_le : Real.log (2 / delta) ≤ (Real.log (20 * kappa / 3) + 1) * Real.log (2 / eta) := by
      rw [h_log_eq]
      nlinarith
    have hC_ge : 5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1) ≤ C := by
      have h1 : 5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1) ≤
          5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1) + 1 := by linarith
      exact le_trans h1 (le_max_right _ _)
    have h_mul1 : (c_inv.queryCount 0 : ℝ) * (C_5 : ℝ) ≤
        (C_bi * B * Real.log (2 / delta)) * (C_5 : ℝ) :=
      mul_le_mul_of_nonneg_right hq_bi (Nat.cast_nonneg C_5)
    have h_mul2 : (C_bi * B * Real.log (2 / delta)) * (C_5 : ℝ) ≤
        (5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1)) * Real.sqrt s * Real.log (2 / eta) := by
      have hcoeff_nn : 0 ≤ C_bi * B * (C_5 : ℝ) := by
        have hB_nn : 0 ≤ B := by linarith
        positivity
      calc (C_bi * B * Real.log (2 / delta)) * (C_5 : ℝ)
          = (C_bi * B * (C_5 : ℝ)) * Real.log (2 / delta) := by ring
        _ ≤ (C_bi * B * (C_5 : ℝ)) * ((Real.log (20 * kappa / 3) + 1) * Real.log (2 / eta)) :=
            mul_le_mul_of_nonneg_left h_log_le hcoeff_nn
        _ = (5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1)) * Real.sqrt s * Real.log (2 / eta) := by
            dsimp [B]; ring
    have h_sr_log_nn : 0 ≤ Real.sqrt s * Real.log (2 / eta) := by
      exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have h_mul3 : (5 * kappa * (C_5 : ℝ) * C_bi * (Real.log (20 * kappa / 3) + 1)) *
        Real.sqrt s * Real.log (2 / eta) ≤ C * Real.sqrt s * Real.log (2 / eta) := by
      rw [mul_assoc _ (Real.sqrt s) _, mul_assoc C (Real.sqrt s) _]
      exact mul_le_mul_of_nonneg_right hC_ge h_sr_log_nn
    exact le_trans hq_c_real (le_trans h_mul1 (le_trans h_mul2 h_mul3))
  · intro A O hA hH hsp hA1 hAk haccess
    have hO03 : ∀ k : Fin 5, k ≠ 4 →
        O k ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w k) ℂ := by
      intro k hk
      fin_cases k
      · exact haccess.2.2.2.1.1
      · exact haccess.2.2.2.2.1.1
      · exact haccess.2.2.2.2.2.1.1
      · exact haccess.2.2.2.2.2.2.1
      · exact absurd rfl hk
    let O' : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
        (OptimalQLSP.OracleRegisters N b w k) ℂ := fun k => if k = 4 then 0 else O k
    have haccess' : LinearSystemAccess.IsTwoSidedSparseAccess A s decode (O' 0) (O' 2) (O' 1) (O' 3) := by
      simpa [O'] using haccess
    obtain ⟨M', hBE5', _⟩ := h5 A kappa O' hA hH hsp hA1 hAk haccess'
    have hc5_no4 := Lemma14Proof.no_slot4_of_unitary_zero_oracle hN c_5 O hBE5'.1
    obtain ⟨M, hBE5, _hM_norm, hM_unit, hM_inv_norm, hM_22, _⟩ :=
      h5 A kappa O hA hH hsp hA1 hAk haccess
    have hBE_pad : IsBlockEncoding (zeroAnc (Lemma14Proof.AM N b a_5)) (c_pad.unitary O) 1 0
        (Lemma14Proof.padMat hN2 M) :=
      Lemma14Proof.padCircuit_isBlockEncoding hN hN2 c_5 hO03 hc5_no4 hBE5
    obtain ⟨hMpad_unit, hMpad_inv⟩ := Lemma14Proof.padMat_isUnit_and_inv hN2 hM_unit
    have hMpad_inv_norm : specNorm (Lemma14Proof.padMat hN2 M)⁻¹ ≤ B := by
      rw [hMpad_inv]
      refine le_trans (Lemma14Proof.specNorm_padMat_le hN2 M⁻¹) ?_
      exact max_le hM_inv_norm hB_ge1
    let O_pad : (k : Fin 1) → Matrix (BlockSlot (Lemma14Proof.AM N b a_5) (Lemma14Proof.NBlock N) k)
        (BlockSlot (Lemma14Proof.AM N b a_5) (Lemma14Proof.NBlock N) k) ℂ := fun _ => c_pad.unitary O
    have hBE_inv := h_inv (Lemma14Proof.padMat hN2 M) O_pad hMpad_unit hMpad_inv_norm hBE_pad
    have hc_unit : c.unitary O ∈ Matrix.unitaryGroup (Qubits (Lemma14Proof.AFinal N a') × Fin N) ℂ :=
      Lemma14Proof.circuit_unitary_mem_unitaryGroup c
        (Lemma14Proof.compileInv_steps_oracleUnitary c_pad c_inv
          (Lemma14Proof.padCircuit_steps_oracleUnitary hN hN2 c_5 hO03))
    refine ⟨hc_unit, ?_⟩
    let f : Fin N ↪ Fin (Lemma14Proof.NBlock N) :=
      ⟨fun i => Lemma14Proof.blockEquiv N (zeroAnc (Nat.clog 2 N + 1), i), fun i j h => by
        have h1 := (Lemma14Proof.blockEquiv N).injective h
        exact congrArg Prod.snd h1⟩
    let E : Matrix (Fin (Lemma14Proof.NBlock N)) (Fin (Lemma14Proof.NBlock N)) ℂ :=
      (1 : ℂ) • (Matrix.of fun p q => c_inv.unitary O_pad (zeroAnc a', p) (zeroAnc a', q)) -
        ((3 / (4 * B) : ℝ) : ℂ) • (Lemma14Proof.padMat hN2 M)⁻¹
    have hE_norm : specNorm E ≤ delta := by
      simpa [E, Complex.ofReal_one] using hBE_inv.2
    have hsub_eq : E.submatrix f f =
        (Matrix.of fun i j => c.unitary O (zeroAnc (Lemma14Proof.AFinal N a'), i)
          (zeroAnc (Lemma14Proof.AFinal N a'), j)) - ((alpha⁻¹ : ℝ) : ℂ) • A⁻¹ := by
      ext i j
      simp only [E, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        one_mul, Matrix.of_apply]
      have hf : ∀ k : Fin N, f k = Lemma14Proof.blockEquiv N (zeroAnc (Nat.clog 2 N + 1), k) :=
        fun _ => rfl
      rw [hf i, hf j]
      rw [Lemma14Proof.compileInv_entry_eq c_pad c_inv O i j, hMpad_inv,
        Lemma14Proof.padMat_inr_entry hN2 M⁻¹ i j]
      have h22 : M⁻¹ (Sum.inr i) (Sum.inr j) = (Real.sqrt s : ℂ) * A⁻¹ i j := by
        have := congrFun (congrFun hM_22 i) j
        simpa [Matrix.toBlocks₂₂, Matrix.smul_apply, smul_eq_mul] using this
      rw [h22]
      have hcoeff : ((3 / (4 * B) : ℝ) : ℂ) * (Real.sqrt s : ℂ) = ((alpha⁻¹ : ℝ) : ℂ) := by
        have hsq_ne : Real.sqrt s ≠ 0 := by linarith
        have hk_ne : kappa ≠ 0 := by linarith
        have hreal : (3 / (4 * B)) * Real.sqrt s = alpha⁻¹ := by
          dsimp [B, alpha]
          field_simp [hsq_ne, hk_ne]
          ring
        rw [← Complex.ofReal_mul, hreal]
      rw [← mul_assoc, hcoeff]
    have h_sub_norm : specNorm ((Matrix.of fun i j => c.unitary O (zeroAnc (Lemma14Proof.AFinal N a'), i)
        (zeroAnc (Lemma14Proof.AFinal N a'), j)) - ((alpha⁻¹ : ℝ) : ℂ) • A⁻¹) ≤ delta := by
      rw [← hsub_eq]
      exact le_trans (Lemma14Proof.specNorm_submatrix_inj_le f E) hE_norm
    rw [Lemma14Proof.specNorm_real_smul_sub halpha_pos]
    calc alpha * specNorm ((Matrix.of fun i j => c.unitary O (zeroAnc (Lemma14Proof.AFinal N a'), i)
            (zeroAnc (Lemma14Proof.AFinal N a'), j)) - ((alpha⁻¹ : ℝ) : ℂ) • A⁻¹)
        ≤ alpha * delta := mul_le_mul_of_nonneg_left h_sub_norm halpha_pos.le
      _ = eta := by
          dsimp [alpha, delta]
          field_simp [show kappa ≠ 0 by linarith]
