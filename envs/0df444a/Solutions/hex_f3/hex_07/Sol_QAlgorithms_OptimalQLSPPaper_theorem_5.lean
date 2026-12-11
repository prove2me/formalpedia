-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T20:51:57.542965+00:00
-- url     : https://prove2.me/submissions/8768acda-5e22-41a0-bde9-384fcfa46fb5

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Theorems.hex_a3.hex_96.Thm_QAlgorithms_OptimalQLSPPaper_lemma_8_proposition_9

set_option autoImplicit false

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace Theorem5Proof

open QAlgorithms QAlgorithms.OptimalQLSPPaper
open scoped Matrix.Norms.L2Operator

/-! ### Section 1: Basis vectors, permutation unitaries, and block-diagonal unitaries -/

private def eb {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ :=
  Pi.single x (1 : ℂ)

private lemma eb_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    eb x y = if y = x then 1 else 0 := by
  simp [eb, Pi.single_apply]

private lemma mulVec_eb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x y : ι) :
    (M *ᵥ eb x) y = M y x := by
  rw [eb, Matrix.mulVec_single_one]; rfl

private lemma mulVec_eb_of_act_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {x y : ι} (h : act M (ket x) = ket y) :
    M *ᵥ eb x = eb y := by
  have h' := congrArg WithLp.ofLp h
  simpa [act, ket, eb, EuclideanSpace.single] using h'

private lemma mulVec_eb_of_act_ket_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) {x y : ι}
    (h : act M (ket x) = ket y) :
    star M *ᵥ eb y = eb x := by
  have h1 := mulVec_eb_of_act_ket h
  have h2 := congrArg (fun v => star M *ᵥ v) h1
  rw [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff'.mp hM, Matrix.one_mulVec] at h2
  exact h2.symm

private lemma conjTranspose_mul_entry_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (p q : ι) :
    (Aᴴ * B) p q = ∑ x : ι, star ((A *ᵥ eb p) x) * (B *ᵥ eb q) x := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply, mulVec_eb, mulVec_eb]

private def permMat {α : Type*} [DecidableEq α] (σ : α ≃ α) : Matrix α α ℂ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

private lemma permMat_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) :
    permMat σ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
  rw [Finset.sum_eq_single (σ y)]
  · by_cases hyz : y = z
    · subst hyz
      simp [permMat]
    · have hne : σ y ≠ σ z := fun h => hyz (σ.injective h)
      simp [permMat, hyz, hne]
  · intro x _ hx
    simp [permMat, hx]
  · intro hx
    exact False.elim (hx (Finset.mem_univ _))

private lemma permMat_mulVec_eb {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) (y : α) :
    permMat σ *ᵥ eb y = eb (σ y) := by
  ext x
  rw [mulVec_eb, eb_apply, permMat, Matrix.of_apply]

private noncomputable def diagBlockMat {I α β : Type*}
    (e : I ≃ α × β) (U : α → Matrix β β ℂ) : Matrix I I ℂ :=
  letI := Classical.decEq α
  (Matrix.of fun p q : α × β => if p.1 = q.1 then U p.1 p.2 q.2 else 0).submatrix e e

private lemma diagBlockMat_mem_unitaryGroup {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : I ≃ α × β) {U : α → Matrix β β ℂ} (hU : ∀ a, U a ∈ Matrix.unitaryGroup β ℂ) :
    diagBlockMat e U ∈ Matrix.unitaryGroup I ℂ := by
  let _ := Classical.decEq α
  let B : Matrix (α × β) (α × β) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then U p.1 p.2 q.2 else 0
  have hB : Bᴴ * B = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hpq1 : p.1 = q.1
    · rw [Finset.sum_eq_single p.1]
      · have hUa := Matrix.mem_unitaryGroup_iff'.mp (hU p.1)
        rw [Matrix.star_eq_conjTranspose] at hUa
        have hsum : ∑ b : β, Bᴴ p (p.1, b) * B (p.1, b) q = ((U p.1)ᴴ * U p.1) p.2 q.2 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [B, Matrix.conjTranspose_apply, hpq1]
        rw [hsum, hUa, Matrix.one_apply]
        by_cases hpq2 : p.2 = q.2
        · have hpq : p = q := Prod.ext hpq1 hpq2
          simp [hpq]
        · have hpq : p ≠ q := fun h => hpq2 (congrArg Prod.snd h)
          simp [hpq, hpq2]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [B, Matrix.conjTranspose_apply, ha]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hpq : p ≠ q := fun h => hpq1 (congrArg Prod.fst h)
      rw [if_neg hpq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases ha : a = p.1
      · have ha2 : a ≠ q.1 := by rw [ha]; exact hpq1
        simp [B, Matrix.conjTranspose_apply, ha2]
      · simp [B, Matrix.conjTranspose_apply, ha]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (B.submatrix e e)ᴴ * (B.submatrix e e) = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hB, Matrix.submatrix_one_equiv]

private lemma diagBlockMat_mulVec_eb {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : I ≃ α × β) (U : α → Matrix β β ℂ) (x : I) {a : α} {b : β} (hx : e x = (a, b)) :
    diagBlockMat e U *ᵥ eb x = ∑ b' : β, U a b' b • eb (e.symm (a, b')) := by
  let _ := Classical.decEq α
  ext y
  rw [mulVec_eb, diagBlockMat, Matrix.submatrix_apply, Matrix.of_apply, hx]
  have hrhs : (∑ b' : β, U a b' b • eb (e.symm (a, b'))) y =
      ∑ b' : β, U a b' b * (if y = e.symm (a, b') then 1 else 0) := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, eb_apply]
  rw [hrhs]
  by_cases ha : (e y).1 = a
  · have hsum : ∑ b' : β, U a b' b * (if y = e.symm (a, b') then 1 else 0) =
        U a (e y).2 b := by
      rw [Finset.sum_eq_single (e y).2]
      · have hy : y = e.symm (a, (e y).2) := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext ha rfl
        rw [if_pos hy, mul_one]
      · intro b' _ hb'
        have hne : y ≠ e.symm (a, b') := by
          intro h
          have h' := congrArg (fun z => (e z).2) h
          rw [Equiv.apply_symm_apply] at h'
          exact hb' h'.symm
        rw [if_neg hne, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [if_pos ha, ha, hsum]
  · rw [if_neg ha]
    symm
    refine Finset.sum_eq_zero fun b' _ => ?_
    have hne : y ≠ e.symm (a, b') := by
      intro h
      have h' := congrArg (fun z => (e z).1) h
      rw [Equiv.apply_symm_apply] at h'
      exact ha h'
    rw [if_neg hne, mul_zero]

private lemma diagBlockMat_mulVec_eb_one {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : I ≃ α × β) (U : α → Matrix β β ℂ) (x : I) {a : α} {b : β}
    (hx : e x = (a, b)) (hUa : U a = 1) :
    diagBlockMat e U *ᵥ eb x = eb x := by
  rw [diagBlockMat_mulVec_eb e U x hx, hUa, Finset.sum_eq_single b]
  · simp [← hx]
  · intro b' _ hb'
    simp [hb']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### Section 2: FiniteOracleCircuit structural, unitarity, and step-action lemmas -/

private lemma controlled_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    controlled U ∈ Matrix.unitaryGroup (Bool × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU'
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨bp, xp⟩
  rcases q with ⟨bq, xq⟩
  cases bp <;> cases bq
  · have h0 : ∑ x : κ, (controlled U)ᴴ (false, xp) (false, x) * controlled U (false, x) (false, xq) =
        if xp = xq then 1 else 0 := by
      rw [Finset.sum_eq_single xp]
      · simp [controlled, Matrix.conjTranspose_apply, Matrix.one_apply]
      · intro x _ hx
        simp [controlled, Matrix.conjTranspose_apply, Matrix.one_apply, hx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have h1 : ∑ x : κ, (controlled U)ᴴ (false, xp) (true, x) * controlled U (true, x) (false, xq) = 0 := by
      simp [controlled, Matrix.conjTranspose_apply]
    rw [h1, h0, zero_add]
    by_cases hx : xp = xq <;> simp [hx]
  · simp [controlled, Matrix.conjTranspose_apply]
  · simp [controlled, Matrix.conjTranspose_apply]
  · have h0 : ∑ x : κ, (controlled U)ᴴ (true, xp) (false, x) * controlled U (false, x) (true, xq) = 0 := by
      simp [controlled, Matrix.conjTranspose_apply]
    have h1 : ∑ x : κ, (controlled U)ᴴ (true, xp) (true, x) * controlled U (true, x) (true, xq) =
        (Uᴴ * U) xp xq := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [controlled, Matrix.conjTranspose_apply]
    rw [h1, h0, add_zero, hU', Matrix.one_apply]
    by_cases hx : xp = xq <;> simp [hx]

private lemma kronecker_one_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] (w : ℕ)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.kronecker U (1 : Matrix (Fin w) (Fin w) ℂ) ∈ Matrix.unitaryGroup (α × Fin w) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU'
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases p with ⟨ap, wp⟩
  rcases q with ⟨aq, wq⟩
  by_cases hw : wp = wq
  · subst hw
    have hsum : ∑ a : α, ∑ w' : Fin w,
        (Matrix.kronecker U (1 : Matrix (Fin w) (Fin w) ℂ))ᴴ (ap, wp) (a, w') *
        Matrix.kronecker U (1 : Matrix (Fin w) (Fin w) ℂ) (a, w') (aq, wp) =
        (Uᴴ * U) ap aq := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single wp]
      · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro w' _ hw'
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hw']
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum, hU', Matrix.one_apply]
    by_cases ha : ap = aq <;> simp [ha]
  · have hne : (ap, wp) ≠ (aq, wq) := fun h => hw (congrArg Prod.snd h)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun w' _ => ?_
    by_cases hw' : w' = wp
    · have hw2 : w' ≠ wq := by rw [hw']; exact hw
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hw2]
    · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hw']

private lemma step_mat_mem_unitaryGroup {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    {O : (k : Fin r) → Matrix (J k) (J k) ℂ} (hO : ∀ k, O k ∈ Matrix.unitaryGroup (J k) ℂ)
    (s : FiniteOracleStep J ctl I) :
    s.mat O ∈ Matrix.unitaryGroup I ℂ := by
  cases s with
  | known U => exact U.2
  | query k adj w layout =>
      have hk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
        cases adj
        · exact hO k
        · exact Unitary.star_mem (hO k)
      have hkron := kronecker_one_mem_unitaryGroup w hk
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hkron ⊢
      change ((Matrix.kronecker (if adj then star (O k) else O k)
          (1 : Matrix (Fin w) (Fin w) ℂ)).submatrix layout layout)ᴴ *
        (Matrix.kronecker (if adj then star (O k) else O k)
          (1 : Matrix (Fin w) (Fin w) ℂ)).submatrix layout layout = 1
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hkron,
        Matrix.submatrix_one_equiv]
  | controlledQuery k _ adj w layout =>
      have hk : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
        cases adj
        · exact hO k
        · exact Unitary.star_mem (hO k)
      have hctl := controlled_mem_unitaryGroup (kronecker_one_mem_unitaryGroup w hk)
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hctl ⊢
      change ((controlled (Matrix.kronecker (if adj then star (O k) else O k)
          (1 : Matrix (Fin w) (Fin w) ℂ))).submatrix layout layout)ᴴ *
        (controlled (Matrix.kronecker (if adj then star (O k) else O k)
          (1 : Matrix (Fin w) (Fin w) ℂ))).submatrix layout layout = 1
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hctl,
        Matrix.submatrix_one_equiv]

private lemma circuit_unitary_mem_unitaryGroup {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) {O : (k : Fin r) → Matrix (J k) (J k) ℂ}
    (hsteps : ∀ s ∈ c, s.mat O ∈ Matrix.unitaryGroup I ℂ) :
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
  exact hsteps s hs

private lemma circuit_unitary_nil {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary ([] : FiniteOracleCircuit J ctl I) O = 1 := rfl

private lemma circuit_unitary_cons {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J ctl I) (c : FiniteOracleCircuit J ctl I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary (s :: c) O = FiniteOracleCircuit.unitary c O * s.mat O := by
  simp [FiniteOracleCircuit.unitary]

private lemma circuit_unitary_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c₁ c₂ : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary (c₁ ++ c₂) O =
      FiniteOracleCircuit.unitary c₂ O * FiniteOracleCircuit.unitary c₁ O := by
  simp [FiniteOracleCircuit.unitary]

private lemma circuit_mulVec_cons {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J ctl I) (c : FiniteOracleCircuit J ctl I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (v : I → ℂ) :
    FiniteOracleCircuit.unitary (s :: c) O *ᵥ v =
      FiniteOracleCircuit.unitary c O *ᵥ (s.mat O *ᵥ v) := by
  rw [circuit_unitary_cons, Matrix.mulVec_mulVec]

private lemma step_mat_known {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (FiniteOracleStep.known U : FiniteOracleStep J ctl I).mat O = (U : Matrix I I ℂ) := rfl

private lemma controlled_conjTranspose {κ : Type*} [DecidableEq κ] (U : Matrix κ κ ℂ) :
    (controlled U)ᴴ = controlled (Uᴴ) := by
  ext p q
  rcases p with ⟨bp, xp⟩; rcases q with ⟨bq, xq⟩
  rw [Matrix.conjTranspose_apply]
  by_cases h : bp = bq
  · subst h
    cases bp
    · by_cases hx : xp = xq
      · subst hx; simp [controlled, Matrix.conjTranspose_apply]
      · simp [controlled, Matrix.conjTranspose_apply, hx, Ne.symm hx]
    · simp [controlled, Matrix.conjTranspose_apply]
  · have h' : bq ≠ bp := fun h1 => h h1.symm
    simp [controlled, h, h']

private lemma kronecker_one_conjTranspose {α : Type*} [DecidableEq α] (w : ℕ)
    (U : Matrix α α ℂ) :
    (Matrix.kronecker U (1 : Matrix (Fin w) (Fin w) ℂ))ᴴ =
      Matrix.kronecker Uᴴ (1 : Matrix (Fin w) (Fin w) ℂ) := by
  ext p q
  rcases p with ⟨ap, wp⟩; rcases q with ⟨aq, wq⟩
  rw [Matrix.conjTranspose_apply]
  unfold Matrix.kronecker
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  by_cases hw : wp = wq
  · subst hw; simp
  · simp [hw, Ne.symm hw]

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
  | cons a as ih =>
      simp [ih, Matrix.conjTranspose_mul]

private lemma circuitAdj_unitary {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    (circuitAdj c).unitary O = (c.unitary O)ᴴ := by
  unfold circuitAdj FiniteOracleCircuit.unitary
  rw [list_prod_conjTranspose, List.map_map, List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => stepAdj_mat O s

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
  refine List.countP_congr fun s _ => ?_
  simp only [Function.comp_apply]
  exact iff_of_eq (congrArg (· = true) (stepAdj_queryCount_pred k s))

private lemma controlledQuery_mulVec_eb_false {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (k : Fin r) (hk : ctl k = true) (adj : Bool) (w : ℕ) (layout : I ≃ Bool × (J k × Fin w))
    {x : I} (hx : (layout x).1 = false) :
    (FiniteOracleStep.controlledQuery k hk adj w layout).mat O *ᵥ eb x = eb x := by
  ext y
  rw [mulVec_eb, eb_apply, FiniteOracleStep.mat, Matrix.submatrix_apply, controlled,
    Matrix.of_apply, hx]
  by_cases hy : (layout y).1 = false
  · rw [if_pos hy]
    simp only [hy, Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hne : (layout y).2 ≠ (layout x).2 := by
        intro h2
        apply hxy
        apply layout.injective
        exact Prod.ext (hy.trans hx.symm) h2
      simp [hxy, hne]
  · have hne1 : (layout y).1 ≠ (layout x).1 := by rw [hx]; exact hy
    have hne2 : y ≠ x := fun h => hne1 (congrArg (fun z => (layout z).1) h)
    rw [if_neg hy, if_neg hne2]

private lemma controlledQuery_mulVec_eb_true_of_eb {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (k : Fin r) (hk : ctl k = true) (adj : Bool) (w : ℕ) (layout : I ≃ Bool × (J k × Fin w))
    {x : I} {j j' : J k} {rest : Fin w}
    (hx : layout x = (true, (j, rest)))
    (hO : (if adj then star (O k) else O k) *ᵥ eb j = eb j') :
    (FiniteOracleStep.controlledQuery k hk adj w layout).mat O *ᵥ eb x =
      eb (layout.symm (true, (j', rest))) := by
  ext y
  rw [mulVec_eb, eb_apply, FiniteOracleStep.mat, Matrix.submatrix_apply, controlled,
    Matrix.of_apply, hx]
  dsimp only
  have hOentry : (if adj then star (O k) else O k) (layout y).2.1 j =
      if (layout y).2.1 = j' then 1 else 0 := by
    have := congrFun hO (layout y).2.1
    simpa [mulVec_eb, eb_apply] using this
  by_cases hy : y = layout.symm (true, (j', rest))
  · subst hy
    simp only [Equiv.apply_symm_apply] at hOentry ⊢
    simp only [↓reduceIte, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_one]
    exact hOentry
  · rw [if_neg hy]
    by_cases hb : (layout y).1 = true
    · rw [if_pos hb]
      simp only [hb, ↓reduceIte, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hw : (layout y).2.2 = rest
      · have hj : (layout y).2.1 ≠ j' := by
          intro hj
          apply hy
          apply layout.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hb (Prod.ext hj hw)
        rw [hOentry, if_neg hj, zero_mul]
      · simp [hw]
    · have hb' : (layout y).1 ≠ true := hb
      rw [if_neg hb']

/-! ### Section 3: Bitstring helpers and fixed unitary gadgets -/

private def xorBits {n : ℕ} (x y : Qubits n) : Qubits n :=
  fun i => xor (x i) (y i)

private lemma xorBits_zeroAnc_left {n : ℕ} (x : Qubits n) : xorBits (zeroAnc n) x = x := by
  funext i; cases h : x i <;> simp [xorBits, zeroAnc, h]

private lemma xorBits_cancel_right {n : ℕ} (x y : Qubits n) : xorBits (xorBits x y) y = x := by
  funext i; cases hx : x i <;> cases hy : y i <;> simp [xorBits, hx, hy]

private lemma xorBits_self_eq_zeroAnc {n : ℕ} (r : Qubits n) : xorBits r r = zeroAnc n := by
  funext i; cases hr : r i <;> simp [xorBits, zeroAnc, hr]

private lemma bitsToNat_zeroAnc (n : ℕ) : bitsToNat (zeroAnc n) = 0 := by
  simp [bitsToNat, zeroAnc]

private lemma bitsToNat_natToBits {n k : ℕ} (hk : k < 2 ^ n) : bitsToNat (natToBits n k) = k := by
  rw [← bitsEquivFin_apply]
  simp [natToBits, Nat.mod_eq_of_lt hk]

private lemma natToBits_zero (n : ℕ) : natToBits n 0 = zeroAnc n := by
  rw [← bitsToNat_zeroAnc n, natToBits_bitsToNat]

private lemma zeroAnc_add_bits {b : ℕ} (x : Qubits b) : zeroAnc b + x = x := by
  have hz : zeroAnc b = (0 : Qubits b) := rfl
  rw [hz, zero_add]

private lemma zeroAnc_append {a b : ℕ} :
    (qubitsAppendEquiv a b).symm (zeroAnc a, zeroAnc b) = zeroAnc (a + b) := by
  apply (qubitsAppendEquiv a b).injective
  rw [Equiv.apply_symm_apply]
  ext i <;> rfl

private noncomputable def unifVec {n : ℕ} (d : ℕ) (x : Qubits n) : ℝ :=
  (if x = zeroAnc n then 1 else 0) + (if bitsToNat x < d then (Real.sqrt d)⁻¹ else 0)

private lemma unifVec_norm_sq {n d : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ n) :
    ∑ x : Qubits n, unifVec d x ^ 2 = 2 * (1 + (Real.sqrt d)⁻¹) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_sq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
  have hsd_inv_sq : (Real.sqrt d)⁻¹ ^ 2 = (d : ℝ)⁻¹ := by
    rw [sq, ← mul_inv, hsd_sq]
  have he0_zero : bitsToNat (zeroAnc n) < d := by
    rw [bitsToNat_zeroAnc]; exact hd1
  have hexp : ∀ x : Qubits n, unifVec d x ^ 2 =
      (if x = zeroAnc n then 1 else 0) +
      (if x = zeroAnc n then 2 * (Real.sqrt d)⁻¹ else 0) +
      (if bitsToNat x < d then (d : ℝ)⁻¹ else 0) := fun x => by
    unfold unifVec
    by_cases hx : x = zeroAnc n
    · subst hx
      simp only [↓reduceIte, he0_zero]
      linarith [hsd_inv_sq]
    · by_cases hlt : bitsToNat x < d
      · simp only [hx, ↓reduceIte, hlt, zero_add]
        exact hsd_inv_sq
      · simp [hx, hlt]
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ x : Qubits n, (if x = zeroAnc n then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ x : Qubits n, (if x = zeroAnc n then 2 * (Real.sqrt d)⁻¹ else 0) =
      2 * (Real.sqrt d)⁻¹ := by simp
  have h3 : ∑ x : Qubits n, (if bitsToNat x < d then (d : ℝ)⁻¹ else 0) = 1 := by
    have hbij : ∑ x : Qubits n, (if bitsToNat x < d then (d : ℝ)⁻¹ else 0) =
        ∑ k : Fin (2 ^ n), (if (k : ℕ) < d then (d : ℝ)⁻¹ else 0) := by
      refine Fintype.sum_equiv (bitsEquivFin n) _ _ fun x => ?_
      simp [bitsEquivFin_apply]
    rw [hbij, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun k : Fin (2 ^ n) => (k : ℕ) < d).card = d := by
      have himg : Finset.univ.filter (fun k : Fin (2 ^ n) => (k : ℕ) < d) =
          Finset.univ.image (fun l : Fin d => ⟨l.val, lt_of_lt_of_le l.isLt hd2n⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
        · rintro ⟨l, hl⟩; rw [← hl]; exact l.isLt
      rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
        Finset.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  rw [h1, h2, h3]
  ring

private noncomputable def unifNorm (n d : ℕ) : ℝ :=
  Real.sqrt (∑ x : Qubits n, unifVec d x ^ 2)

private noncomputable def unifMat (n d : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y =>
    2 * ((unifVec d x / unifNorm n d : ℝ) : ℂ) * ((unifVec d y / unifNorm n d : ℝ) : ℂ) -
      if x = y then 1 else 0

private lemma unifMat_mem_unitaryGroup {n d : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ n) :
    unifMat n d ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  let S : ℝ := ∑ x : Qubits n, unifVec d x ^ 2
  have hS : S = 2 * (1 + (Real.sqrt d)⁻¹) := unifVec_norm_sq hd1 hd2n
  have hS_pos : 0 < S := by
    rw [hS]
    have : (0 : ℝ) ≤ (Real.sqrt d)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  let nv : ℝ := unifNorm n d
  have hnv_sq : nv ^ 2 = S := Real.sq_sqrt hS_pos.le
  have hunit : ∑ y : Qubits n, (unifVec d y / nv) * (unifVec d y / nv) = 1 := by
    have h : ∑ y : Qubits n, (unifVec d y / nv) * (unifVec d y / nv) = S / nv ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h, hnv_sq, div_self hS_pos.ne']
  have hunitC : ∑ y : Qubits n, ((unifVec d y / nv : ℝ) : ℂ) * ((unifVec d y / nv : ℝ) : ℂ) = 1 := by
    exact_mod_cast hunit
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ y : Qubits n,
      (unifMat n d)ᴴ x y * unifMat n d y z =
        (4 * ((unifVec d x / nv : ℝ) : ℂ) * ((unifVec d z / nv : ℝ) : ℂ)) *
          (((unifVec d y / nv : ℝ) : ℂ) * ((unifVec d y / nv : ℝ) : ℂ)) -
        (if y = x then 2 * ((unifVec d x / nv : ℝ) : ℂ) * ((unifVec d z / nv : ℝ) : ℂ) else 0) -
        (if y = z then 2 * ((unifVec d x / nv : ℝ) : ℂ) * ((unifVec d z / nv : ℝ) : ℂ) else 0) +
        (if y = x then if y = z then 1 else 0 else 0) := fun y => by
    rw [Matrix.conjTranspose_apply]
    simp only [unifMat, Matrix.of_apply]
    change star (2 * ((unifVec d y / nv : ℝ) : ℂ) * ((unifVec d x / nv : ℝ) : ℂ) -
        if y = x then (1 : ℂ) else 0) *
      (2 * ((unifVec d y / nv : ℝ) : ℂ) * ((unifVec d z / nv : ℝ) : ℂ) -
        if y = z then (1 : ℂ) else 0) = _
    have hst : star (2 * ((unifVec d y / nv : ℝ) : ℂ) * ((unifVec d x / nv : ℝ) : ℂ) -
        if y = x then (1 : ℂ) else 0) =
        2 * ((unifVec d y / nv : ℝ) : ℂ) * ((unifVec d x / nv : ℝ) : ℂ) -
          if y = x then (1 : ℂ) else 0 := by
      by_cases hyx : y = x <;> simp [hyx]
    rw [hst]
    by_cases hyx : y = x
    · subst hyx
      by_cases hyz : y = z
      · subst hyz; simp; ring
      · simp [hyz]; ring
    · by_cases hyz : y = z
      · subst hyz; simp [hyx]; ring
      · simp [hyx, hyz]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hunitC, mul_one]
  have hsum1 : ∑ y : Qubits n, (if y = x then 2 * ((unifVec d x / nv : ℝ) : ℂ) *
      ((unifVec d z / nv : ℝ) : ℂ) else 0) =
      2 * ((unifVec d x / nv : ℝ) : ℂ) * ((unifVec d z / nv : ℝ) : ℂ) := by simp
  have hsum2 : ∑ y : Qubits n, (if y = z then 2 * ((unifVec d x / nv : ℝ) : ℂ) *
      ((unifVec d z / nv : ℝ) : ℂ) else 0) =
      2 * ((unifVec d x / nv : ℝ) : ℂ) * ((unifVec d z / nv : ℝ) : ℂ) := by simp
  have hsum3 : ∑ y : Qubits n, (if y = x then if y = z then (1 : ℂ) else 0 else 0) =
      if x = z then 1 else 0 := by simp
  rw [hsum1, hsum2, hsum3]
  by_cases hxz : x = z <;> simp [hxz] <;> ring

private lemma unifMat_mulVec_zeroAnc {n d : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ n) :
    unifMat n d *ᵥ eb (zeroAnc n) =
      ∑ l : Fin d, ((Real.sqrt d : ℂ)⁻¹) • eb (natToBits n l) := by
  let S : ℝ := ∑ x : Qubits n, unifVec d x ^ 2
  have hS : S = 2 * (1 + (Real.sqrt d)⁻¹) := unifVec_norm_sq hd1 hd2n
  have hS_pos : 0 < S := by
    rw [hS]
    have : (0 : ℝ) ≤ (Real.sqrt d)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  have hv0 : unifVec d (zeroAnc n) = 1 + (Real.sqrt d)⁻¹ := by
    have he0 : bitsToNat (zeroAnc n) < d := by rw [bitsToNat_zeroAnc]; exact hd1
    simp [unifVec, he0]
  have hcoeff : ∀ x : Qubits n,
      2 * (unifVec d x / unifNorm n d) * (unifVec d (zeroAnc n) / unifNorm n d) = unifVec d x := by
    intro x
    have hsq : unifNorm n d * unifNorm n d = S := Real.mul_self_sqrt hS_pos.le
    calc 2 * (unifVec d x / unifNorm n d) * (unifVec d (zeroAnc n) / unifNorm n d)
        = unifVec d x * (2 * unifVec d (zeroAnc n) / (unifNorm n d * unifNorm n d)) := by ring
      _ = unifVec d x * (S / S) := by rw [hsq, hv0, ← hS]
      _ = unifVec d x := by rw [div_self hS_pos.ne', mul_one]
  ext x
  rw [mulVec_eb]
  simp only [unifMat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply]
  have hlhs : (2 * ((unifVec d x / unifNorm n d : ℝ) : ℂ) *
        ((unifVec d (zeroAnc n) / unifNorm n d : ℝ) : ℂ) -
      if x = zeroAnc n then 1 else 0) =
      if bitsToNat x < d then (Real.sqrt d : ℂ)⁻¹ else 0 := by
    have hcC : 2 * ((unifVec d x / unifNorm n d : ℝ) : ℂ) *
        ((unifVec d (zeroAnc n) / unifNorm n d : ℝ) : ℂ) = (unifVec d x : ℂ) := by
      exact_mod_cast hcoeff x
    rw [hcC]
    unfold unifVec
    by_cases hx : x = zeroAnc n
    · subst hx
      by_cases hlt : bitsToNat (zeroAnc n) < d <;> simp [hlt]
    · by_cases hlt : bitsToNat x < d <;> simp [hx, hlt]
  rw [hlhs]
  by_cases hlt : bitsToNat x < d
  · rw [if_pos hlt]
    have hnat : natToBits n (bitsToNat x) = x := natToBits_bitsToNat x
    rw [Finset.sum_eq_single ⟨bitsToNat x, hlt⟩]
    · simp [hnat]
    · intro l _ hl
      have hne : x ≠ natToBits n l.val := by
        intro h
        apply hl
        apply Fin.ext
        have := congrArg bitsToNat h
        rw [bitsToNat_natToBits (lt_of_lt_of_le l.isLt hd2n)] at this
        exact this.symm
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · rw [if_neg hlt]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : x ≠ natToBits n l.val := by
      intro h
      apply hlt
      have := congrArg bitsToNat h
      rw [bitsToNat_natToBits (lt_of_lt_of_le l.isLt hd2n)] at this
      rw [this]
      exact l.isLt
    simp [hne]

private noncomputable def rotQ (d : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt (1 + (d : ℝ) * ‖z‖ ^ 2)

private noncomputable def rotU (d : ℕ) (z : ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  let a : ℂ := ((rotQ d z : ℂ))⁻¹
  let b : ℂ := (Real.sqrt d : ℂ) * z * ((rotQ d z : ℂ))⁻¹
  Matrix.of fun r c =>
    match r, c with
    | (false, false), (false, false) => a
    | (true, false),  (false, false) => b
    | (false, false), (true, false)  => -star b
    | (true, false),  (true, false)  => star a
    | (false, true),  (false, true)  => 1
    | (true, true),   (true, true)   => 1
    | _, _ => 0

private lemma rotU_mem_unitaryGroup (d : ℕ) (z : ℂ) :
    rotU d z ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  let q : ℝ := rotQ d z
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hq_sq : (q : ℂ) * (q : ℂ) = ((1 + (d : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  have hst_q : star ((rotQ d z : ℂ))⁻¹ = ((rotQ d z : ℂ))⁻¹ := by simp
  have hst_sd : star (Real.sqrt d : ℂ) = (Real.sqrt d : ℂ) := by simp
  have hnorm : ((rotQ d z : ℂ))⁻¹ * ((rotQ d z : ℂ))⁻¹ +
      ((Real.sqrt d : ℂ) * z * ((rotQ d z : ℂ))⁻¹) *
        (star z * (Real.sqrt d : ℂ) * ((rotQ d z : ℂ))⁻¹) = 1 := by
    have hsd_sq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
    have hz_sq : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc ((rotQ d z : ℂ))⁻¹ * ((rotQ d z : ℂ))⁻¹ +
          ((Real.sqrt d : ℂ) * z * ((rotQ d z : ℂ))⁻¹) *
            (star z * (Real.sqrt d : ℂ) * ((rotQ d z : ℂ))⁻¹)
        = (1 + (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) * (star z * z)) *
            (((rotQ d z : ℂ))⁻¹ * ((rotQ d z : ℂ))⁻¹) := by ring
      _ = ((q : ℂ) * (q : ℂ)) * (((q : ℂ))⁻¹ * ((q : ℂ))⁻¹) := by
          rw [hsd_sq, hz_sq, hq_sq]; dsimp only [q]; push_cast; ring
      _ = 1 := by rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero hq_ne hq_ne)]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨p0, p1⟩; rcases q' with ⟨q0, q1⟩
  cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;>
    simp only [rotU, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_star, star_neg, star_mul, hst_q, hst_sd,
      mul_zero, add_zero, zero_add, mul_one, star_one, ↓reduceIte,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_true, true_and,
      star_zero, zero_mul]
  · exact Eq.trans (by ring) hnorm
  · ring
  · ring
  · exact Eq.trans (by ring) hnorm

private lemma rotU_mulVec_z (d : ℕ) (z : ℂ) :
    rotU d z *ᵥ eb (false, false) =
      (((Real.sqrt (1 + (d : ℝ) * ‖z‖ ^ 2) : ℂ))⁻¹) • eb (false, false) +
      ((Real.sqrt d : ℂ) * z * ((Real.sqrt (1 + (d : ℝ) * ‖z‖ ^ 2) : ℂ))⁻¹) • eb (true, false) := by
  ext r
  rw [mulVec_eb]
  rcases r with ⟨r0, r1⟩
  cases r0 <;> cases r1 <;> simp [rotU, rotQ, eb_apply]

private noncomputable def hMinus4 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | (false, false), (false, false) => ((Real.sqrt 2 : ℂ))⁻¹
    | (false, true),  (false, false) => -((Real.sqrt 2 : ℂ))⁻¹
    | (false, false), (false, true)  => ((Real.sqrt 2 : ℂ))⁻¹
    | (false, true),  (false, true)  => ((Real.sqrt 2 : ℂ))⁻¹
    | (true, false),  (true, false)  => 1
    | (true, true),   (true, true)   => 1
    | _, _ => 0

private lemma hMinus4_mem_unitaryGroup :
    hMinus4 ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hinv : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hs2_sq]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩
  cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;>
    simp [hMinus4, Matrix.conjTranspose_apply, hinv] <;> norm_num

private lemma hMinus4_mulVec_z :
    hMinus4 *ᵥ eb (false, false) =
      ((Real.sqrt 2 : ℂ))⁻¹ • eb (false, false) +
      (-((Real.sqrt 2 : ℂ))⁻¹) • eb (false, true) := by
  ext r
  rw [mulVec_eb]
  rcases r with ⟨r0, r1⟩
  cases r0 <;> cases r1 <;> simp [hMinus4, eb_apply]

/-! ### Section 4: Register layout equivalences and oracle step actions -/

private abbrev StateCoord (N b : ℕ) :=
  (Bool × Bool) × Bool × Qubits (Nat.clog 2 N) × Qubits (Nat.clog 2 N) × Qubits b ×
    (Fin N × Fin N ⊕ Fin N)

private abbrev AncWidth (N b : ℕ) : ℕ :=
  3 + (Nat.clog 2 N + Nat.clog 2 N + b)

private def bool3Equiv : Qubits 3 ≃ (Bool × Bool) × Bool where
  toFun q := ((q 0, q 1), q 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv q := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨b0, b1⟩, b2⟩
    rfl

private def stateEquiv (N b : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃ StateCoord N b where
  toFun x :=
    let p := qubitsAppendEquiv 3 (Nat.clog 2 N + Nat.clog 2 N + b) x.1
    let lblCtl := bool3Equiv p.1
    let q := qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b p.2
    let r12 := qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N) q.1
    (lblCtl.1, lblCtl.2, r12.1, r12.2, q.2, x.2)
  invFun c :=
    let p1 := bool3Equiv.symm (c.1, c.2.1)
    let r12 := (qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (c.2.2.1, c.2.2.2.1)
    let p2 := (qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm (r12, c.2.2.2.2.1)
    ((qubitsAppendEquiv 3 (Nat.clog 2 N + Nat.clog 2 N + b)).symm (p1, p2), c.2.2.2.2.2)
  left_inv x := by
    rcases x with ⟨anc, s⟩
    dsimp only
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv c := by
    rcases c with ⟨⟨b0, b1⟩, ctl, r1, r2, v, s⟩
    dsimp only
    simp only [Equiv.apply_symm_apply]

private def st {N b : ℕ} (c : StateCoord N b) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) :=
  (stateEquiv N b).symm c

private lemma st_zeroAnc {N b : ℕ} (s : Fin N × Fin N ⊕ Fin N) :
    st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N), zeroAnc b, s) =
      (zeroAnc (AncWidth N b), s) := by
  apply (stateEquiv N b).injective
  rw [st, Equiv.apply_symm_apply]
  ext <;> rfl

private abbrev Rest0 (N b : ℕ) := (Bool × Bool) × Qubits b × (Fin N × Fin N ⊕ Fin N)
private abbrev Rest1 (N : ℕ) := (Bool × Bool) × (Fin N × Fin N ⊕ Fin N)

private noncomputable def equiv0 (N b w : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Bool × (OptimalQLSP.OracleRegisters N b w 0 × Fin (Fintype.card (Rest0 N b))) :=
  (stateEquiv N b).trans
    { toFun := fun c =>
        (c.2.1,
          ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (c.2.2.1, c.2.2.2.1),
           Fintype.equivFin (Rest0 N b) (c.1, c.2.2.2.2.1, c.2.2.2.2.2)))
      invFun := fun y =>
        let r12 := qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N) y.2.1
        let rest := (Fintype.equivFin (Rest0 N b)).symm y.2.2
        (rest.1, y.1, r12.1, r12.2, rest.2.1, rest.2.2)
      left_inv := fun c => by
        rcases c with ⟨lbl, ctl, r1, r2, v, s⟩
        dsimp only
        simp
      right_inv := fun y => by
        rcases y with ⟨ctl, r12, r⟩
        let r12' : Qubits (Nat.clog 2 N + Nat.clog 2 N) := r12
        let r12_p := qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N) r12'
        let rest := (Fintype.equivFin (Rest0 N b)).symm r
        change (ctl,
          ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (r12_p.1, r12_p.2),
            Fintype.equivFin (Rest0 N b) (rest.1, rest.2.1, rest.2.2))) = (ctl, r12', r)
        simp [r12_p, rest] }

private noncomputable def equiv1 (N b w : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Bool × (OptimalQLSP.OracleRegisters N b w 1 × Fin (Fintype.card (Rest1 N))) :=
  (stateEquiv N b).trans
    { toFun := fun c =>
        (c.2.1,
          ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
              ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (c.2.2.1, c.2.2.2.1),
               c.2.2.2.2.1),
           Fintype.equivFin (Rest1 N) (c.1, c.2.2.2.2.2)))
      invFun := fun y =>
        let r12v := qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b y.2.1
        let r12 := qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N) r12v.1
        let rest := (Fintype.equivFin (Rest1 N)).symm y.2.2
        (rest.1, y.1, r12.1, r12.2, r12v.2, rest.2)
      left_inv := fun c => by
        rcases c with ⟨lbl, ctl, r1, r2, v, s⟩
        dsimp only
        simp
      right_inv := fun y => by
        rcases y with ⟨ctl, r12v, r⟩
        let r12v' : Qubits (Nat.clog 2 N + Nat.clog 2 N + b) := r12v
        let r12v_p := qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b r12v'
        let r12 := qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N) r12v_p.1
        let rest := (Fintype.equivFin (Rest1 N)).symm r
        change (ctl,
          ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
              ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (r12.1, r12.2),
               r12v_p.2),
            Fintype.equivFin (Rest1 N) (rest.1, rest.2))) = (ctl, r12v', r)
        simp [r12, r12v_p, rest] }

private lemma equiv0_ctl {N b w : ℕ} (c : StateCoord N b) :
    (equiv0 N b w (st c)).1 = c.2.1 := by
  simp [equiv0, st]

private lemma equiv1_ctl {N b w : ℕ} (c : StateCoord N b) :
    (equiv1 N b w (st c)).1 = c.2.1 := by
  simp [equiv1, st]

private lemma equiv0_symm_apply {N b w : ℕ} (lbl : Bool × Bool) (r1 r2 : Qubits (Nat.clog 2 N))
    (v : Qubits b) (s : Fin N × Fin N ⊕ Fin N) :
    (equiv0 N b w).symm
      (true, ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (r1, r2),
        Fintype.equivFin (Rest0 N b) (lbl, v, s))) =
      st (lbl, true, r1, r2, v, s) := by
  apply (equiv0 N b w).injective
  simp [equiv0, st]

private lemma equiv1_symm_apply {N b w : ℕ} (lbl : Bool × Bool) (r1 r2 : Qubits (Nat.clog 2 N))
    (v : Qubits b) (s : Fin N × Fin N ⊕ Fin N) :
    (equiv1 N b w).symm
      (true, ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
        ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm (r1, r2), v),
        Fintype.equivFin (Rest1 N) (lbl, s))) =
      st (lbl, true, r1, r2, v, s) := by
  apply (equiv1 N b w).injective
  simp [equiv1, st]

/-! ### Section 5: Factoring local registers for diagBlockMat -/

private def reg2Equiv (N b : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      ((Bool × Bool) × Bool × Qubits (Nat.clog 2 N) × Qubits b × (Fin N × Fin N ⊕ Fin N)) ×
        Qubits (Nat.clog 2 N) :=
  (stateEquiv N b).trans
    { toFun := fun c => ((c.1, c.2.1, c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2), c.2.2.2.1)
      invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2.1, p.2, p.1.2.2.2.1, p.1.2.2.2.2)
      left_inv := fun c => by rcases c with ⟨a, b', c', d, e, f⟩; rfl
      right_inv := fun p => by rcases p with ⟨⟨a, b', c', e, f⟩, d⟩; rfl }

private def lblEquiv (N b : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      (Bool × Qubits (Nat.clog 2 N) × Qubits (Nat.clog 2 N) × Qubits b ×
        (Fin N × Fin N ⊕ Fin N)) × (Bool × Bool) :=
  (stateEquiv N b).trans
    { toFun := fun c => ((c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2), c.1)
      invFun := fun p => (p.2, p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2)
      left_inv := fun c => by rcases c with ⟨a, b', c', d, e, f⟩; rfl
      right_inv := fun p => by rcases p with ⟨⟨b', c', d, e, f⟩, a⟩; rfl }

/-! ### Section 6: The known unitaries of c_R and c_L -/

private def permR0Fn (N b : ℕ) : StateCoord N b → StateCoord N b
  | (lbl, ctl, r1, r2, v, Sum.inr j) =>
      ((lbl.1, !lbl.2), !ctl, xorBits r1 (natToBits (Nat.clog 2 N) j), r2, v, Sum.inr j)
  | (lbl, ctl, r1, r2, v, Sum.inl p) => (lbl, ctl, r1, r2, v, Sum.inl p)

private lemma permR0Fn_invol {N b : ℕ} (c : StateCoord N b) : permR0Fn N b (permR0Fn N b c) = c := by
  rcases c with ⟨⟨b0, b1⟩, ctl, r1, r2, v, s⟩
  cases s with
  | inl p => rfl
  | inr j =>
      simp [permR0Fn, Bool.not_not, xorBits_cancel_right]

private def permR0Equiv (N b : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) :=
  (stateEquiv N b).trans
    (({ toFun := permR0Fn N b
        invFun := permR0Fn N b
        left_inv := permR0Fn_invol
        right_inv := permR0Fn_invol } : StateCoord N b ≃ StateCoord N b).trans
      (stateEquiv N b).symm)

private lemma permR0Equiv_st {N b : ℕ} (c : StateCoord N b) :
    permR0Equiv N b (st c) = st (permR0Fn N b c) := by
  simp [permR0Equiv, st]

private noncomputable def KR0 (N d b : ℕ) (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ Nat.clog 2 N) :
    Matrix.unitaryGroup (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ :=
  let Uunif := diagBlockMat (reg2Equiv N b) (fun key =>
    match key.2.2.2.2 with
    | Sum.inr _ => unifMat (Nat.clog 2 N) d
    | Sum.inl _ => 1)
  let hUunif : Uunif ∈ Matrix.unitaryGroup _ ℂ := by
    refine diagBlockMat_mem_unitaryGroup _ fun key => ?_
    cases key.2.2.2.2 with
    | inr _ => exact unifMat_mem_unitaryGroup hd1 hd2n
    | inl _ => exact one_mem _
  ⟨Uunif * permMat (permR0Equiv N b),
    mul_mem hUunif (permMat_mem_unitaryGroup (permR0Equiv N b))⟩

private lemma KR0_mulVec_inl {N d b : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (p : Fin N × Fin N) :
    ((KR0 N d b hd1 hd2n :
        Matrix (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N))
          (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ) *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inl p)) =
      eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p)) := by
  rw [← st_zeroAnc (Sum.inl p : Fin N × Fin N ⊕ Fin N)]
  change (_ * permMat (permR0Equiv N b)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, permMat_mulVec_eb, permR0Equiv_st]
  have hp : permR0Fn N b
      ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p) =
      ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p) := rfl
  rw [hp]
  refine diagBlockMat_mulVec_eb_one
    (a := ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p))
    (b := zeroAnc (Nat.clog 2 N)) _ _ _ ?_ rfl
  simp [reg2Equiv, st]

private lemma KR0_mulVec_inr {N d b : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (j : Fin N) :
    ((KR0 N d b hd1 hd2n :
        Matrix (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N))
          (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ) *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inr j)) =
      ∑ l : Fin d, ((Real.sqrt d : ℂ)⁻¹) •
        eb (st ((false, true), true, natToBits (Nat.clog 2 N) j,
          natToBits (Nat.clog 2 N) l, zeroAnc b, Sum.inr j)) := by
  rw [← st_zeroAnc (Sum.inr j : Fin N × Fin N ⊕ Fin N)]
  change (_ * permMat (permR0Equiv N b)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, permMat_mulVec_eb, permR0Equiv_st]
  have hp : permR0Fn N b
      ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inr j) =
      ((false, true), true, natToBits (Nat.clog 2 N) j, zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inr j) := by
    simp [permR0Fn, xorBits_zeroAnc_left]
  rw [hp, diagBlockMat_mulVec_eb
    (a := ((false, true), true, natToBits (Nat.clog 2 N) j, zeroAnc b, Sum.inr j))
    (b := zeroAnc (Nat.clog 2 N)) _ _ _ (by simp [reg2Equiv, st])]
  have hrow : ∀ l : Qubits (Nat.clog 2 N),
      unifMat (Nat.clog 2 N) d l (zeroAnc (Nat.clog 2 N)) =
        (∑ m : Fin d, ((Real.sqrt d : ℂ)⁻¹) • eb (natToBits (Nat.clog 2 N) m)) l := by
    intro l
    rw [← mulVec_eb (unifMat (Nat.clog 2 N) d), unifMat_mulVec_zeroAnc hd1 hd2n]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply] at hrow
  have hcomb : ∑ l : Qubits (Nat.clog 2 N),
      unifMat (Nat.clog 2 N) d l (zeroAnc (Nat.clog 2 N)) •
        eb ((reg2Equiv N b).symm
          (((false, true), true, natToBits (Nat.clog 2 N) j, zeroAnc b, Sum.inr j), l)) =
      ∑ l : Qubits (Nat.clog 2 N),
        (∑ m : Fin d, ((Real.sqrt d : ℂ)⁻¹) *
          (if l = natToBits (Nat.clog 2 N) m then 1 else 0)) •
          eb (st ((false, true), true, natToBits (Nat.clog 2 N) j, l, zeroAnc b, Sum.inr j)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrow l]
    have hs : (reg2Equiv N b).symm
        (((false, true), true, natToBits (Nat.clog 2 N) j, zeroAnc b, Sum.inr j), l) =
        st ((false, true), true, natToBits (Nat.clog 2 N) j, l, zeroAnc b, Sum.inr j) := by
      apply (reg2Equiv N b).injective
      simp [reg2Equiv, st]
    rw [hs]
  rw [hcomb]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (natToBits (Nat.clog 2 N) m)]
  · simp
  · intro l _ hl
    simp [hl]
  · intro hm
    exact False.elim (hm (Finset.mem_univ _))

private def permR1Fn (N b : ℕ) : StateCoord N b → StateCoord N b
  | ((false, false), ctl, r1, r2, v, Sum.inl (i, j)) =>
      ((false, false), !ctl, xorBits r1 (natToBits (Nat.clog 2 N) i),
        xorBits r2 (natToBits (Nat.clog 2 N) j), v, Sum.inl (i, j))
  | ((false, true), true, r1, r2, v, Sum.inr j) =>
      if h : bitsToNat r1 = j.val ∧ bitsToNat r2 < N then
        ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N), v,
          Sum.inl (⟨bitsToNat r2, h.2⟩, j))
      else ((false, true), true, r1, r2, v, Sum.inr j)
  | ((false, true), false, r1, r2, v, Sum.inl (i', j)) =>
      if r1 = zeroAnc (Nat.clog 2 N) ∧ r2 = zeroAnc (Nat.clog 2 N) then
        ((false, true), true, natToBits (Nat.clog 2 N) j, natToBits (Nat.clog 2 N) i', v,
          Sum.inr j)
      else ((false, true), false, r1, r2, v, Sum.inl (i', j))
  | c => c

private lemma permR1Fn_invol {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (c : StateCoord N b) :
    permR1Fn N b (permR1Fn N b c) = c := by
  rcases c with ⟨⟨b0, b1⟩, ctl, r1, r2, v, s⟩
  cases b0 <;> cases b1
  · cases s with
    | inl p =>
        rcases p with ⟨i, j⟩
        simp [permR1Fn, Bool.not_not, xorBits_cancel_right]
    | inr j =>
        simp [permR1Fn]
  · cases ctl
    · cases s with
      | inl p =>
          rcases p with ⟨i', j⟩
          by_cases h0 : r1 = zeroAnc (Nat.clog 2 N) ∧ r2 = zeroAnc (Nat.clog 2 N)
          · have hj : bitsToNat (natToBits (Nat.clog 2 N) j.val) = j.val :=
              bitsToNat_natToBits (lt_of_lt_of_le j.isLt hN2)
            have hi : bitsToNat (natToBits (Nat.clog 2 N) i'.val) = i'.val :=
              bitsToNat_natToBits (lt_of_lt_of_le i'.isLt hN2)
            simp [permR1Fn, h0.1, h0.2, hj, hi, i'.isLt]
          · simp [permR1Fn, h0]
      | inr j =>
          simp [permR1Fn]
    · cases s with
      | inl p =>
          simp [permR1Fn]
      | inr j =>
          by_cases h : bitsToNat r1 = j.val ∧ bitsToNat r2 < N
          · have hr1 : natToBits (Nat.clog 2 N) j.val = r1 := by
              rw [← h.1, natToBits_bitsToNat]
            have hr2 : natToBits (Nat.clog 2 N) (bitsToNat r2) = r2 := natToBits_bitsToNat r2
            simp [permR1Fn, h, hr1, hr2]
          · simp [permR1Fn, h]
  · simp [permR1Fn]
  · simp [permR1Fn]

private def permR1Equiv (N b : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) :=
  (stateEquiv N b).trans
    (({ toFun := permR1Fn N b
        invFun := permR1Fn N b
        left_inv := permR1Fn_invol hN2
        right_inv := permR1Fn_invol hN2 } : StateCoord N b ≃ StateCoord N b).trans
      (stateEquiv N b).symm)

private lemma permR1Equiv_st {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (c : StateCoord N b) :
    permR1Equiv N b hN2 (st c) = st (permR1Fn N b c) := by
  simp [permR1Equiv, st]

private noncomputable def KR1 (N b : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    Matrix.unitaryGroup (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ :=
  ⟨permMat (permR1Equiv N b hN2), permMat_mem_unitaryGroup _⟩

private lemma KR1_mulVec_z {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (i j : Fin N) :
    ((KR1 N b hN2 : Matrix _ _ ℂ) *ᵥ
      eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl (i, j)))) =
      eb (st ((false, false), true, natToBits (Nat.clog 2 N) i,
        natToBits (Nat.clog 2 N) j, zeroAnc b, Sum.inl (i, j))) := by
  change permMat (permR1Equiv N b hN2) *ᵥ _ = _
  rw [permMat_mulVec_eb, permR1Equiv_st]
  simp [permR1Fn, xorBits_zeroAnc_left]

private lemma KR1_mulVec_u {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (i' j : Fin N) :
    ((KR1 N b hN2 : Matrix _ _ ℂ) *ᵥ
      eb (st ((false, true), true, natToBits (Nat.clog 2 N) j,
        natToBits (Nat.clog 2 N) i', zeroAnc b, Sum.inr j))) =
      eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl (i', j))) := by
  change permMat (permR1Equiv N b hN2) *ᵥ _ = _
  rw [permMat_mulVec_eb, permR1Equiv_st]
  have hj : bitsToNat (natToBits (Nat.clog 2 N) j.val) = j.val :=
    bitsToNat_natToBits (lt_of_lt_of_le j.isLt hN2)
  have hi : bitsToNat (natToBits (Nat.clog 2 N) i'.val) = i'.val :=
    bitsToNat_natToBits (lt_of_lt_of_le i'.isLt hN2)
  congr 1
  dsimp only [permR1Fn]
  rw [dif_pos ⟨hj, by rw [hi]; exact i'.isLt⟩]
  simp [hi]

private noncomputable def KR2 (N d b : ℕ) (decode : Qubits b → ℂ) :
    Matrix.unitaryGroup (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ :=
  ⟨diagBlockMat (lblEquiv N b) (fun key =>
      if key.1 = true then rotU d (decode key.2.2.2.1) else 1),
    diagBlockMat_mem_unitaryGroup _ fun key => by
      by_cases h : key.1 = true
      · simp [h, rotU_mem_unitaryGroup]
      · simp [h, one_mem]⟩

private lemma KR2_mulVec_z {N d b : ℕ} (decode : Qubits b → ℂ)
    (r1 r2 : Qubits (Nat.clog 2 N)) (v : Qubits b) (s : Fin N × Fin N ⊕ Fin N) :
    ((KR2 N d b decode : Matrix _ _ ℂ) *ᵥ eb (st ((false, false), true, r1, r2, v, s))) =
      ((Real.sqrt (1 + (d : ℝ) * ‖decode v‖ ^ 2) : ℂ)⁻¹) •
        eb (st ((false, false), true, r1, r2, v, s)) +
      ((Real.sqrt d : ℂ) * decode v * (Real.sqrt (1 + (d : ℝ) * ‖decode v‖ ^ 2) : ℂ)⁻¹) •
        eb (st ((true, false), true, r1, r2, v, s)) := by
  change diagBlockMat (lblEquiv N b) _ *ᵥ _ = _
  rw [diagBlockMat_mulVec_eb (a := (true, r1, r2, v, s)) (b := (false, false)) _ _ _
    (by simp [lblEquiv, st])]
  simp only [↓reduceIte]
  have hrot : ∀ l : Bool × Bool, rotU d (decode v) l (false, false) =
      ((Real.sqrt (1 + (d : ℝ) * ‖decode v‖ ^ 2) : ℂ)⁻¹ • eb (false, false) +
        ((Real.sqrt d : ℂ) * decode v * (Real.sqrt (1 + (d : ℝ) * ‖decode v‖ ^ 2) : ℂ)⁻¹) •
          eb (true, false)) l := by
    intro l
    rw [← mulVec_eb (rotU d (decode v)), rotU_mulVec_z]
  have hs : ∀ l : Bool × Bool,
      (lblEquiv N b).symm ((true, r1, r2, v, s), l) = st (l, true, r1, r2, v, s) := by
    intro l; apply (lblEquiv N b).injective; simp [lblEquiv, st]
  simp_rw [hs, hrot]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp [eb_apply, add_comm]

private lemma KR2_mulVec_false {N d b : ℕ} (decode : Qubits b → ℂ)
    (lbl : Bool × Bool) (r1 r2 : Qubits (Nat.clog 2 N)) (v : Qubits b)
    (s : Fin N × Fin N ⊕ Fin N) :
    ((KR2 N d b decode : Matrix _ _ ℂ) *ᵥ eb (st (lbl, false, r1, r2, v, s))) =
      eb (st (lbl, false, r1, r2, v, s)) := by
  refine diagBlockMat_mulVec_eb_one (a := (false, r1, r2, v, s)) (b := lbl) _ _ _
    (by simp [lblEquiv, st]) ?_
  simp

private def permR3Fn (N b : ℕ) : StateCoord N b → StateCoord N b
  | (lbl, ctl, r1, r2, v, Sum.inl (i, j)) =>
      if lbl.2 = false then
        (lbl, !ctl, xorBits r1 (natToBits (Nat.clog 2 N) i),
          xorBits r2 (natToBits (Nat.clog 2 N) j), v, Sum.inl (i, j))
      else (lbl, ctl, r1, r2, v, Sum.inl (i, j))
  | c => c

private lemma permR3Fn_invol {N b : ℕ} (c : StateCoord N b) : permR3Fn N b (permR3Fn N b c) = c := by
  rcases c with ⟨⟨b0, b1⟩, ctl, r1, r2, v, s⟩
  cases s with
  | inl p =>
      rcases p with ⟨i, j⟩
      cases b1 <;> simp [permR3Fn, xorBits_cancel_right]
  | inr j =>
      simp [permR3Fn]

private def permR3Equiv (N b : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) :=
  (stateEquiv N b).trans
    (({ toFun := permR3Fn N b
        invFun := permR3Fn N b
        left_inv := permR3Fn_invol
        right_inv := permR3Fn_invol } : StateCoord N b ≃ StateCoord N b).trans
      (stateEquiv N b).symm)

private lemma permR3Equiv_st {N b : ℕ} (c : StateCoord N b) :
    permR3Equiv N b (st c) = st (permR3Fn N b c) := by
  simp [permR3Equiv, st]

private noncomputable def KR3 (N b : ℕ) :
    Matrix.unitaryGroup (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ :=
  ⟨permMat (permR3Equiv N b), permMat_mem_unitaryGroup _⟩

private lemma KR3_mulVec_zr {N b : ℕ} (b0 : Bool) (i j : Fin N) :
    ((KR3 N b : Matrix _ _ ℂ) *ᵥ
      eb (st ((b0, false), true, natToBits (Nat.clog 2 N) i,
        natToBits (Nat.clog 2 N) j, zeroAnc b, Sum.inl (i, j)))) =
      eb (st ((b0, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl (i, j))) := by
  change permMat (permR3Equiv N b) *ᵥ _ = _
  rw [permMat_mulVec_eb, permR3Equiv_st]
  simp [permR3Fn, xorBits_self_eq_zeroAnc]

private lemma KR3_mulVec_u {N b : ℕ} (p : Fin N × Fin N) :
    ((KR3 N b : Matrix _ _ ℂ) *ᵥ
      eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p))) =
      eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p)) := by
  change permMat (permR3Equiv N b) *ᵥ _ = _
  rw [permMat_mulVec_eb, permR3Equiv_st]
  rcases p with ⟨i, j⟩
  simp [permR3Fn]

private def permL0Fn (N b : ℕ) : StateCoord N b → StateCoord N b
  | (lbl, ctl, r1, r2, v, Sum.inr k) =>
      ((!lbl.1, lbl.2), !ctl, xorBits r1 (natToBits (Nat.clog 2 N) k), r2, v, Sum.inr k)
  | (lbl, ctl, r1, r2, v, Sum.inl p) => (lbl, ctl, r1, r2, v, Sum.inl p)

private lemma permL0Fn_invol {N b : ℕ} (c : StateCoord N b) : permL0Fn N b (permL0Fn N b c) = c := by
  rcases c with ⟨⟨b0, b1⟩, ctl, r1, r2, v, s⟩
  cases s with
  | inl p => rfl
  | inr k => simp [permL0Fn, Bool.not_not, xorBits_cancel_right]

private def permL0Equiv (N b : ℕ) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) :=
  (stateEquiv N b).trans
    (({ toFun := permL0Fn N b
        invFun := permL0Fn N b
        left_inv := permL0Fn_invol
        right_inv := permL0Fn_invol } : StateCoord N b ≃ StateCoord N b).trans
      (stateEquiv N b).symm)

private lemma permL0Equiv_st {N b : ℕ} (c : StateCoord N b) :
    permL0Equiv N b (st c) = st (permL0Fn N b c) := by
  simp [permL0Equiv, st]

private noncomputable def KL0 (N d b : ℕ) (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ Nat.clog 2 N) :
    Matrix.unitaryGroup (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ :=
  let Uh : Matrix _ _ ℂ := diagBlockMat (lblEquiv N b) (fun key =>
    match key.2.2.2.2 with
    | Sum.inl _ => hMinus4
    | Sum.inr _ => 1)
  let hUh : Uh ∈ Matrix.unitaryGroup _ ℂ := by
    refine diagBlockMat_mem_unitaryGroup _ fun key => ?_
    cases key.2.2.2.2 with
    | inl _ => exact hMinus4_mem_unitaryGroup
    | inr _ => exact one_mem _
  let Uunif : Matrix _ _ ℂ := diagBlockMat (reg2Equiv N b) (fun key =>
    match key.2.2.2.2 with
    | Sum.inr _ => unifMat (Nat.clog 2 N) d
    | Sum.inl _ => 1)
  let hUunif : Uunif ∈ Matrix.unitaryGroup _ ℂ := by
    refine diagBlockMat_mem_unitaryGroup _ fun key => ?_
    cases key.2.2.2.2 with
    | inr _ => exact unifMat_mem_unitaryGroup hd1 hd2n
    | inl _ => exact one_mem _
  ⟨Uh * Uunif * permMat (permL0Equiv N b),
    mul_mem (mul_mem hUh hUunif) (permMat_mem_unitaryGroup (permL0Equiv N b))⟩

private lemma KL0_mulVec_inl {N d b : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (p : Fin N × Fin N) :
    ((KL0 N d b hd1 hd2n :
        Matrix (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N))
          (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ) *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inl p)) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl p)) +
      (-((Real.sqrt 2 : ℂ)⁻¹)) •
        eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl p)) := by
  rw [← st_zeroAnc (Sum.inl p : Fin N × Fin N ⊕ Fin N)]
  change (_ * _ * permMat (permL0Equiv N b)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, permMat_mulVec_eb, permL0Equiv_st]
  have hp : permL0Fn N b
      ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p) =
      ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p) := rfl
  rw [hp, diagBlockMat_mulVec_eb_one
    (a := ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p))
    (b := zeroAnc (Nat.clog 2 N)) _ _ _ (by simp [reg2Equiv, st]) rfl]
  rw [diagBlockMat_mulVec_eb
    (a := (false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p))
    (b := (false, false)) _ _ _ (by simp [lblEquiv, st])]
  have hhm : ∀ l : Bool × Bool, hMinus4 l (false, false) =
      (((Real.sqrt 2 : ℂ))⁻¹ • eb (false, false) +
        (-((Real.sqrt 2 : ℂ))⁻¹) • eb (false, true)) l := by
    intro l
    rw [← mulVec_eb hMinus4, hMinus4_mulVec_z]
  have hs : ∀ l : Bool × Bool,
      (lblEquiv N b).symm ((false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p), l) =
      st (l, false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p) := by
    intro l; apply (lblEquiv N b).injective; simp [lblEquiv, st]
  simp_rw [hs, hhm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp [eb_apply, add_comm]

private lemma KL0_mulVec_inr {N d b : ℕ} (hd1 : 1 ≤ d) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (k : Fin N) :
    ((KL0 N d b hd1 hd2n :
        Matrix (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N))
          (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ) *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inr k)) =
      ∑ l : Fin d, ((Real.sqrt d : ℂ)⁻¹) •
        eb (st ((true, false), true, natToBits (Nat.clog 2 N) k,
          natToBits (Nat.clog 2 N) l, zeroAnc b, Sum.inr k)) := by
  rw [← st_zeroAnc (Sum.inr k : Fin N × Fin N ⊕ Fin N)]
  change (_ * _ * permMat (permL0Equiv N b)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, permMat_mulVec_eb, permL0Equiv_st]
  have hp : permL0Fn N b
      ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inr k) =
      ((true, false), true, natToBits (Nat.clog 2 N) k, zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inr k) := by
    simp [permL0Fn, xorBits_zeroAnc_left]
  rw [hp, diagBlockMat_mulVec_eb
    (a := ((true, false), true, natToBits (Nat.clog 2 N) k, zeroAnc b, Sum.inr k))
    (b := zeroAnc (Nat.clog 2 N)) _ _ _ (by simp [reg2Equiv, st])]
  have hrow : ∀ l : Qubits (Nat.clog 2 N),
      unifMat (Nat.clog 2 N) d l (zeroAnc (Nat.clog 2 N)) =
        (∑ m : Fin d, ((Real.sqrt d : ℂ)⁻¹) • eb (natToBits (Nat.clog 2 N) m)) l := by
    intro l
    rw [← mulVec_eb (unifMat (Nat.clog 2 N) d), unifMat_mulVec_zeroAnc hd1 hd2n]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply] at hrow
  have hcomb : ∑ l : Qubits (Nat.clog 2 N),
      unifMat (Nat.clog 2 N) d l (zeroAnc (Nat.clog 2 N)) •
        eb ((reg2Equiv N b).symm
          (((true, false), true, natToBits (Nat.clog 2 N) k, zeroAnc b, Sum.inr k), l)) =
      ∑ l : Qubits (Nat.clog 2 N),
        (∑ m : Fin d, ((Real.sqrt d : ℂ)⁻¹) *
          (if l = natToBits (Nat.clog 2 N) m then 1 else 0)) •
          eb (st ((true, false), true, natToBits (Nat.clog 2 N) k, l, zeroAnc b, Sum.inr k)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrow l]
    have hs : (reg2Equiv N b).symm
        (((true, false), true, natToBits (Nat.clog 2 N) k, zeroAnc b, Sum.inr k), l) =
        st ((true, false), true, natToBits (Nat.clog 2 N) k, l, zeroAnc b, Sum.inr k) := by
      apply (reg2Equiv N b).injective
      simp [reg2Equiv, st]
    rw [hs]
  rw [hcomb]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (natToBits (Nat.clog 2 N) m)]
  · rw [if_pos rfl, mul_one, Matrix.mulVec_smul]
    congr 1
    exact diagBlockMat_mulVec_eb_one
      (a := (true, natToBits (Nat.clog 2 N) k, natToBits (Nat.clog 2 N) m, zeroAnc b, Sum.inr k))
      (b := (true, false)) _ _ _ (by simp [lblEquiv, st]) rfl
  · intro l _ hl
    simp [hl]
  · intro hm
    exact False.elim (hm (Finset.mem_univ _))

private def permL1Fn (N b : ℕ) : StateCoord N b → StateCoord N b
  | ((true, false), true, r1, r2, v, Sum.inr k) =>
      if h : bitsToNat r1 = k.val ∧ bitsToNat r2 < N then
        ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N), v,
          Sum.inl (k, ⟨bitsToNat r2, h.2⟩))
      else ((true, false), true, r1, r2, v, Sum.inr k)
  | ((true, false), false, r1, r2, v, Sum.inl (k, m)) =>
      if r1 = zeroAnc (Nat.clog 2 N) ∧ r2 = zeroAnc (Nat.clog 2 N) then
        ((true, false), true, natToBits (Nat.clog 2 N) k, natToBits (Nat.clog 2 N) m, v,
          Sum.inr k)
      else ((true, false), false, r1, r2, v, Sum.inl (k, m))
  | c => c

private lemma permL1Fn_invol {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (c : StateCoord N b) :
    permL1Fn N b (permL1Fn N b c) = c := by
  rcases c with ⟨⟨b0, b1⟩, ctl, r1, r2, v, s⟩
  cases b0 <;> cases b1
  · simp [permL1Fn]
  · simp [permL1Fn]
  · cases ctl
    · cases s with
      | inl p =>
          rcases p with ⟨k, m⟩
          by_cases h0 : r1 = zeroAnc (Nat.clog 2 N) ∧ r2 = zeroAnc (Nat.clog 2 N)
          · have hk : bitsToNat (natToBits (Nat.clog 2 N) k.val) = k.val :=
              bitsToNat_natToBits (lt_of_lt_of_le k.isLt hN2)
            have hm : bitsToNat (natToBits (Nat.clog 2 N) m.val) = m.val :=
              bitsToNat_natToBits (lt_of_lt_of_le m.isLt hN2)
            simp [permL1Fn, h0.1, h0.2, hk, hm, m.isLt]
          · simp [permL1Fn, h0]
      | inr k => simp [permL1Fn]
    · cases s with
      | inl p => simp [permL1Fn]
      | inr k =>
          by_cases h : bitsToNat r1 = k.val ∧ bitsToNat r2 < N
          · have hr1 : natToBits (Nat.clog 2 N) k.val = r1 := by
              rw [← h.1, natToBits_bitsToNat]
            have hr2 : natToBits (Nat.clog 2 N) (bitsToNat r2) = r2 := natToBits_bitsToNat r2
            simp [permL1Fn, h, hr1, hr2]
          · simp [permL1Fn, h]
  · simp [permL1Fn]

private def permL1Equiv (N b : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) ≃
      Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N) :=
  (stateEquiv N b).trans
    (({ toFun := permL1Fn N b
        invFun := permL1Fn N b
        left_inv := permL1Fn_invol hN2
        right_inv := permL1Fn_invol hN2 } : StateCoord N b ≃ StateCoord N b).trans
      (stateEquiv N b).symm)

private lemma permL1Equiv_st {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (c : StateCoord N b) :
    permL1Equiv N b hN2 (st c) = st (permL1Fn N b c) := by
  simp [permL1Equiv, st]

private noncomputable def KL1 (N b : ℕ) (hN2 : N ≤ 2 ^ Nat.clog 2 N) :
    Matrix.unitaryGroup (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) ℂ :=
  ⟨permMat (permL1Equiv N b hN2), permMat_mem_unitaryGroup _⟩

private lemma KL1_mulVec_zu {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (b1 : Bool)
    (p : Fin N × Fin N) :
    ((KL1 N b hN2 : Matrix _ _ ℂ) *ᵥ
      eb (st ((false, b1), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p))) =
      eb (st ((false, b1), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl p)) := by
  change permMat (permL1Equiv N b hN2) *ᵥ _ = _
  rw [permMat_mulVec_eb, permL1Equiv_st]
  simp [permL1Fn]

private lemma KL1_mulVec_r {N b : ℕ} (hN2 : N ≤ 2 ^ Nat.clog 2 N) (k m : Fin N) :
    ((KL1 N b hN2 : Matrix _ _ ℂ) *ᵥ
      eb (st ((true, false), true, natToBits (Nat.clog 2 N) k,
        natToBits (Nat.clog 2 N) m, zeroAnc b, Sum.inr k))) =
      eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
        zeroAnc b, Sum.inl (k, m))) := by
  change permMat (permL1Equiv N b hN2) *ᵥ _ = _
  rw [permMat_mulVec_eb, permL1Equiv_st]
  have hk : bitsToNat (natToBits (Nat.clog 2 N) k.val) = k.val :=
    bitsToNat_natToBits (lt_of_lt_of_le k.isLt hN2)
  have hm : bitsToNat (natToBits (Nat.clog 2 N) m.val) = m.val :=
    bitsToNat_natToBits (lt_of_lt_of_le m.isLt hN2)
  congr 1
  dsimp only [permL1Fn]
  rw [dif_pos ⟨hk, by rw [hm]; exact m.isLt⟩]
  simp [hm]

/-! ### Section 7: Circuits c_R, c_L, c, query count, and state evolutions -/

private noncomputable def circR (N d b w : ℕ) (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) :=
  [ .known (KR0 N d b hd1 hd2n)
  , .controlledQuery 0 rfl false (Fintype.card (Rest0 N b)) (equiv0 N b w)
  , .known (KR1 N b hN2)
  , .controlledQuery 1 rfl false (Fintype.card (Rest1 N)) (equiv1 N b w)
  , .known (KR2 N d b decode)
  , .controlledQuery 1 rfl true (Fintype.card (Rest1 N)) (equiv1 N b w)
  , .known (KR3 N b)
  ]

private noncomputable def circL (N d b w : ℕ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) :=
  [ .known (KL0 N d b hd1 hd2n)
  , .controlledQuery 0 rfl false (Fintype.card (Rest0 N b)) (equiv0 N b w)
  , .known (KL1 N b hN2)
  ]

private noncomputable def circTotal (N d b w : ℕ) (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N) :
    FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
      (Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N)) :=
  circR N d b w decode hd1 hN2 hd2n ++ circuitAdj (circL N d b w hd1 hN2 hd2n)

private lemma matrixQueries_circTotal (N d b w : ℕ) (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N) :
    matrixQueries (circTotal N d b w decode hd1 hN2 hd2n) ≤ 4 := by
  unfold matrixQueries circTotal
  simp only [FiniteOracleCircuit.queryCount, List.countP_append]
  have hc0 : (circR N d b w decode hd1 hN2 hd2n).queryCount 0 = 1 := by
    simp [circR, FiniteOracleCircuit.queryCount]
  have hc1 : (circR N d b w decode hd1 hN2 hd2n).queryCount 1 = 2 := by
    simp [circR, FiniteOracleCircuit.queryCount]
  have hc2 : (circR N d b w decode hd1 hN2 hd2n).queryCount 2 = 0 := by
    simp [circR, FiniteOracleCircuit.queryCount]
  have hc3 : (circR N d b w decode hd1 hN2 hd2n).queryCount 3 = 0 := by
    simp [circR, FiniteOracleCircuit.queryCount]
  have hl0 : (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 0 = 1 := by
    rw [circuitAdj_queryCount]; simp [circL, FiniteOracleCircuit.queryCount]
  have hl1 : (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 1 = 0 := by
    rw [circuitAdj_queryCount]; simp [circL, FiniteOracleCircuit.queryCount]
  have hl2 : (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 2 = 0 := by
    rw [circuitAdj_queryCount]; simp [circL, FiniteOracleCircuit.queryCount]
  have hl3 : (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 3 = 0 := by
    rw [circuitAdj_queryCount]; simp [circL, FiniteOracleCircuit.queryCount]
  change (circR N d b w decode hd1 hN2 hd2n).queryCount 0 +
      (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 0 +
    ((circR N d b w decode hd1 hN2 hd2n).queryCount 1 +
      (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 1) +
    ((circR N d b w decode hd1 hN2 hd2n).queryCount 2 +
      (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 2) +
    ((circR N d b w decode hd1 hN2 hd2n).queryCount 3 +
      (circuitAdj (circL N d b w hd1 hN2 hd2n)).queryCount 3) ≤ 4
  omega

private lemma circR_mulVec_inl {N d b w : ℕ} (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    {A : Matrix (Fin N) (Fin N) ℂ}
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (hO1 : IsEntryOracle A decode (O 1)) (i j : Fin N) :
    (circR N d b w decode hd1 hN2 hd2n).unitary O *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inl (i, j)) =
      ((enlQweight d A (i, j) : ℂ)⁻¹) •
        eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl (i, j))) +
      ((Real.sqrt d : ℂ) * A i j * (enlQweight d A (i, j) : ℂ)⁻¹) •
        eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl (i, j))) := by
  rcases hO1 with ⟨hO1_unit, code, hcode_dec, hO1_act⟩
  have hO1_eb : (if false then star (O 1) else O 1) *ᵥ
      ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
        ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
          (natToBits (Nat.clog 2 N) i, natToBits (Nat.clog 2 N) j), zeroAnc b) |>
        fun z : OptimalQLSP.OracleRegisters N b w 1 => eb z) =
      eb ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
        ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
          (natToBits (Nat.clog 2 N) i, natToBits (Nat.clog 2 N) j), code i j) :
          OptimalQLSP.OracleRegisters N b w 1) := by
    have hact := hO1_act i j (zeroAnc b)
    rw [zeroAnc_add_bits] at hact
    exact mulVec_eb_of_act_ket hact
  have hO1_adj_eb : (if true then star (O 1) else O 1) *ᵥ
      ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
        ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
          (natToBits (Nat.clog 2 N) i, natToBits (Nat.clog 2 N) j), code i j) |>
        fun z : OptimalQLSP.OracleRegisters N b w 1 => eb z) =
      eb ((qubitsAppendEquiv (Nat.clog 2 N + Nat.clog 2 N) b).symm
        ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
          (natToBits (Nat.clog 2 N) i, natToBits (Nat.clog 2 N) j), zeroAnc b) :
          OptimalQLSP.OracleRegisters N b w 1) := by
    have hact := hO1_act i j (zeroAnc b)
    rw [zeroAnc_add_bits] at hact
    exact mulVec_eb_of_act_ket_adj hO1_unit hact
  unfold circR
  rw [circuit_mulVec_cons, step_mat_known, KR0_mulVec_inl hd1 hd2n (i, j)]
  rw [circuit_mulVec_cons, controlledQuery_mulVec_eb_false _ _ _ _ _ _ (by simp [equiv0_ctl])]
  rw [circuit_mulVec_cons, step_mat_known, KR1_mulVec_z hN2 i j]
  rw [circuit_mulVec_cons]
  rw [controlledQuery_mulVec_eb_true_of_eb O 1 rfl false (Fintype.card (Rest1 N)) (equiv1 N b w)
    (by simp [equiv1, st]; rfl) hO1_eb]
  rw [equiv1_symm_apply, circuit_mulVec_cons, step_mat_known]
  rw [KR2_mulVec_z decode _ _ (code i j) (Sum.inl (i, j)), hcode_dec i j]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [circuit_mulVec_cons]
  rw [controlledQuery_mulVec_eb_true_of_eb O 1 rfl true (Fintype.card (Rest1 N)) (equiv1 N b w)
    (by simp [equiv1, st]; rfl) hO1_adj_eb]
  rw [equiv1_symm_apply, circuit_mulVec_cons, step_mat_known, KR3_mulVec_zr false i j,
    circuit_unitary_nil, Matrix.one_mulVec]
  rw [circuit_mulVec_cons]
  rw [controlledQuery_mulVec_eb_true_of_eb O 1 rfl true (Fintype.card (Rest1 N)) (equiv1 N b w)
    (by simp [equiv1, st]; rfl) hO1_adj_eb]
  rw [equiv1_symm_apply, circuit_mulVec_cons, step_mat_known, KR3_mulVec_zr true i j,
    circuit_unitary_nil, Matrix.one_mulVec]
  simp only [enlQweight]

private lemma circR_mulVec_inr {N d b w : ℕ} (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (ν : Fin N → Fin d → Fin N)
    (hO0_act : ∀ (j : Fin N) (l : Fin d), act (O 0) (ket2 (Nat.clog 2 N) j l) =
      ket2 (Nat.clog 2 N) j (ν j l))
    (j : Fin N) :
    (circR N d b w decode hd1 hN2 hd2n).unitary O *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inr j) =
      ∑ l : Fin d, ((Real.sqrt d : ℂ)⁻¹) •
        eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl (ν j l, j))) := by
  unfold circR
  rw [circuit_mulVec_cons, step_mat_known, KR0_mulVec_inr hd1 hd2n j, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul]
  congr 1
  have hO0_eb : (if false then star (O 0) else O 0) *ᵥ
      ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
        (natToBits (Nat.clog 2 N) j, natToBits (Nat.clog 2 N) l) |>
        fun z : OptimalQLSP.OracleRegisters N b w 0 => eb z) =
      eb ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
        (natToBits (Nat.clog 2 N) j, natToBits (Nat.clog 2 N) (ν j l)) :
          OptimalQLSP.OracleRegisters N b w 0) := by
    exact mulVec_eb_of_act_ket (hO0_act j l)
  rw [circuit_mulVec_cons]
  rw [controlledQuery_mulVec_eb_true_of_eb O 0 rfl false (Fintype.card (Rest0 N b)) (equiv0 N b w)
    (by simp [equiv0, st]; rfl) hO0_eb]
  rw [equiv0_symm_apply, circuit_mulVec_cons, step_mat_known, KR1_mulVec_u hN2 (ν j l) j]
  rw [circuit_mulVec_cons, controlledQuery_mulVec_eb_false _ _ _ _ _ _ (by simp [equiv1_ctl])]
  rw [circuit_mulVec_cons, step_mat_known, KR2_mulVec_false decode _ _ _ _ _]
  rw [circuit_mulVec_cons, controlledQuery_mulVec_eb_false _ _ _ _ _ _ (by simp [equiv1_ctl])]
  rw [circuit_mulVec_cons, step_mat_known, KR3_mulVec_u (ν j l, j), circuit_unitary_nil,
    Matrix.one_mulVec]

private lemma circL_mulVec_inl {N d b w : ℕ}
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (p : Fin N × Fin N) :
    (circL N d b w hd1 hN2 hd2n).unitary O *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inl p) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl p)) +
      (-((Real.sqrt 2 : ℂ)⁻¹)) •
        eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl p)) := by
  unfold circL
  rw [circuit_mulVec_cons, step_mat_known, KL0_mulVec_inl hd1 hd2n p]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [circuit_mulVec_cons, controlledQuery_mulVec_eb_false _ _ _ _ _ _ (by simp [equiv0_ctl])]
  rw [circuit_mulVec_cons, step_mat_known, KL1_mulVec_zu hN2 false p, circuit_unitary_nil,
    Matrix.one_mulVec]
  rw [circuit_mulVec_cons, controlledQuery_mulVec_eb_false _ _ _ _ _ _ (by simp [equiv0_ctl])]
  rw [circuit_mulVec_cons, step_mat_known, KL1_mulVec_zu hN2 true p, circuit_unitary_nil,
    Matrix.one_mulVec]

private lemma circL_mulVec_inr {N d b w : ℕ}
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    {O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ}
    (ν : Fin N → Fin d → Fin N)
    (hO0_act : ∀ (j : Fin N) (l : Fin d), act (O 0) (ket2 (Nat.clog 2 N) j l) =
      ket2 (Nat.clog 2 N) j (ν j l))
    (k : Fin N) :
    (circL N d b w hd1 hN2 hd2n).unitary O *ᵥ
        eb (zeroAnc (AncWidth N b), Sum.inr k) =
      ∑ l : Fin d, ((Real.sqrt d : ℂ)⁻¹) •
        eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
          zeroAnc b, Sum.inl (k, ν k l))) := by
  unfold circL
  rw [circuit_mulVec_cons, step_mat_known, KL0_mulVec_inr hd1 hd2n k, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul]
  congr 1
  have hO0_eb : (if false then star (O 0) else O 0) *ᵥ
      ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
        (natToBits (Nat.clog 2 N) k, natToBits (Nat.clog 2 N) l) |>
        fun z : OptimalQLSP.OracleRegisters N b w 0 => eb z) =
      eb ((qubitsAppendEquiv (Nat.clog 2 N) (Nat.clog 2 N)).symm
        (natToBits (Nat.clog 2 N) k, natToBits (Nat.clog 2 N) (ν k l)) :
          OptimalQLSP.OracleRegisters N b w 0) := by
    exact mulVec_eb_of_act_ket (hO0_act k l)
  rw [circuit_mulVec_cons]
  rw [controlledQuery_mulVec_eb_true_of_eb O 0 rfl false (Fintype.card (Rest0 N b)) (equiv0 N b w)
    (by simp [equiv0, st]; rfl) hO0_eb]
  rw [equiv0_symm_apply, circuit_mulVec_cons, step_mat_known]
  rw [KL1_mulVec_r hN2 k (ν k l), circuit_unitary_nil, Matrix.one_mulVec]

/-! ### Section 8: Matching the block entry with enlM A ν -/

private lemma circTotal_block_eq_enlM {N d b w : ℕ} (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (A : Matrix (Fin N) (Fin N) ℂ)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (ν : Fin N → Fin d → Fin N)
    (hν_inj : ∀ j, Function.Injective (ν j))
    (hO0_act : ∀ (j : Fin N) (l : Fin d), act (O 0) (ket2 (Nat.clog 2 N) j l) =
      ket2 (Nat.clog 2 N) j (ν j l))
    (hO1 : IsEntryOracle A decode (O 1)) :
    (Matrix.of fun p q : Fin N × Fin N ⊕ Fin N =>
      (circTotal N d b w decode hd1 hN2 hd2n).unitary O
        (zeroAnc (AncWidth N b), p) (zeroAnc (AncWidth N b), q)) = enlM A ν := by
  have hunitary_prod :
      (circTotal N d b w decode hd1 hN2 hd2n).unitary O =
        ((circL N d b w hd1 hN2 hd2n).unitary O)ᴴ *
          (circR N d b w decode hd1 hN2 hd2n).unitary O := by
    unfold circTotal
    rw [circuit_unitary_append, circuitAdj_unitary]
  have hsd_ne : (Real.sqrt d : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have hst_sd : star ((Real.sqrt d : ℂ))⁻¹ = ((Real.sqrt d : ℂ))⁻¹ := by simp
  have hst_s2 : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
  have st_inj : ∀ c₁ c₂ : StateCoord N b, st c₁ = st c₂ ↔ c₁ = c₂ := fun c₁ c₂ =>
    (stateEquiv N b).symm.injective.eq_iff
  ext p q
  rw [Matrix.of_apply, hunitary_prod,
    conjTranspose_mul_entry_eq_dot _ _ (zeroAnc (AncWidth N b), p) (zeroAnc (AncWidth N b), q)]
  unfold enlM enlL
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
  cases p with
  | inl p1 =>
      rw [circL_mulVec_inl hd1 hN2 hd2n O p1]
      cases q with
      | inl p2 =>
          rw [circR_mulVec_inl decode hd1 hN2 hd2n hO1 p2.1 p2.2]
          let z1 := st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
            zeroAnc b, Sum.inl p1)
          let z2 := st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
            zeroAnc b, Sum.inl p2)
          have hsum : ∑ x : Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N),
              star ((((Real.sqrt 2 : ℂ)⁻¹ • eb z1) + (-(Real.sqrt 2 : ℂ)⁻¹ •
                eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl p1)))) x) *
              (((enlQweight d A p2 : ℂ)⁻¹ • eb z2) +
                (((Real.sqrt d : ℂ) * A p2.1 p2.2 * (enlQweight d A p2 : ℂ)⁻¹) •
                  eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                    zeroAnc b, Sum.inl p2)))) x =
              if p1 = p2 then (Real.sqrt 2 : ℂ)⁻¹ * (enlQweight d A p2 : ℂ)⁻¹ else 0 := by
            by_cases hp : p1 = p2
            · subst hp
              rw [Finset.sum_eq_single z1]
              · simp [z1, z2, eb_apply, st_inj, hst_s2]
              · intro x _ hx
                have hz1 : eb z1 x = 0 := by simp [eb_apply, hx]
                have hz2 : eb z2 x = 0 := by simp [z2, z1, eb_apply, hx]
                have hleft0 : eb (st ((false, true), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p1)) x = 0 ∨
                    eb (st ((true, false), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p1)) x = 0 := by
                  by_cases hxu : x = st ((false, true), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p1)
                  · right; simp [hxu, eb_apply, st_inj]
                  · left; simp [eb_apply, hxu]
                rcases hleft0 with h1 | h2
                · simp [hz1, h1]
                · simp [hz2, h2]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            · rw [if_neg hp]
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hx1 : x = z1
              · simp [hx1, z1, z2, eb_apply, st_inj, hp]
              · by_cases hx2 : x = st ((false, true), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p1)
                · simp [hx2, z1, z2, eb_apply, st_inj]
                · simp [eb_apply, hx1, hx2]
          rw [hsum]
          by_cases hp : p1 = p2
          · subst hp; simp
          · simp [hp]
      | inr j2 =>
          rw [circR_mulVec_inr decode hd1 hN2 hd2n ν hO0_act j2]
          have hsum : ∑ x : Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N),
              star ((((Real.sqrt 2 : ℂ)⁻¹ •
                eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl p1))) +
                (-(Real.sqrt 2 : ℂ)⁻¹ •
                eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl p1)))) x) *
              (∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl (ν j2 l, j2)))) x =
              -((Real.sqrt 2 : ℂ)⁻¹) * enlT ν p1 j2 := by
            let u1 := st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
              zeroAnc b, Sum.inl p1)
            rw [Finset.sum_eq_single u1]
            · have hz : eb (st ((false, false), false, zeroAnc (Nat.clog 2 N),
                  zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p1)) u1 = 0 := by
                simp [u1, eb_apply, st_inj]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, zero_add,
                eb_apply, u1, ↓reduceIte, mul_one, star_neg, hst_s2, Finset.sum_apply, st_inj,
                Prod.mk.injEq, true_and, Sum.inl.injEq]
              by_cases hpj : p1.2 = j2 ∧ p1.1 ∈ rowSupport ν j2
              · obtain ⟨l0, hl0⟩ := Finset.mem_image.mp hpj.2
                have hl0_eq : (ν j2 l0, j2) = p1 := Prod.ext hl0.2 hpj.1.symm
                rw [Finset.sum_eq_single l0]
                · simp [enlT, hpj.1, hpj.2, hl0_eq]
                · intro l _ hl
                  have hne : p1 ≠ (ν j2 l, j2) := by
                    intro heq
                    apply hl
                    apply hν_inj j2
                    have hfst : p1.1 = ν j2 l := congrArg Prod.fst heq
                    rw [← hfst, hl0.2]
                  simp [hne]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
              · have h0 : ∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ *
                    (if p1 = (ν j2 l, j2) then 1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun l _ => ?_
                  have hne : p1 ≠ (ν j2 l, j2) := by
                    intro heq
                    apply hpj
                    refine ⟨congrArg Prod.snd heq, ?_⟩
                    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, (congrArg Prod.fst heq).symm⟩
                  simp [hne]
                rw [h0]
                simp [enlT, hpj]
            · intro x _ hx
              by_cases hx0 : x = st ((false, false), false, zeroAnc (Nat.clog 2 N),
                  zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p1)
              · have hright : (∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                    eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                      zeroAnc b, Sum.inl (ν j2 l, j2)))) x = 0 := by
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply]
                  refine Finset.sum_eq_zero fun l _ => ?_
                  simp [hx0, st_inj]
                rw [hright, mul_zero]
              · simp [eb_apply, hx, hx0, u1]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum]
          simp [Matrix.fromBlocks_apply₁₂, neg_mul]
  | inr i1 =>
      rw [circL_mulVec_inr hd1 hN2 hd2n ν hO0_act i1]
      cases q with
      | inl p2 =>
          rw [circR_mulVec_inl decode hd1 hN2 hd2n hO1 p2.1 p2.2]
          let r2 := st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
            zeroAnc b, Sum.inl p2)
          have hsum : ∑ x : Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N),
              star ((∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl (i1, ν i1 l)))) x) *
              (((enlQweight d A p2 : ℂ)⁻¹ •
                eb (st ((false, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl p2))) +
                (((Real.sqrt d : ℂ) * A p2.1 p2.2 * (enlQweight d A p2 : ℂ)⁻¹) • eb r2)) x =
              if p2.1 = i1 ∧ p2.2 ∈ rowSupport ν i1 then
                A i1 p2.2 * (enlQweight d A p2 : ℂ)⁻¹
              else 0 := by
            rw [Finset.sum_eq_single r2]
            · have hz : eb (st ((false, false), false, zeroAnc (Nat.clog 2 N),
                  zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p2)) r2 = 0 := by
                simp [r2, eb_apply, st_inj]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, zero_add,
                eb_apply, r2, ↓reduceIte, mul_one, Finset.sum_apply, st_inj, Prod.mk.injEq,
                true_and, Sum.inl.injEq]
              by_cases hi : p2.1 = i1 ∧ p2.2 ∈ rowSupport ν i1
              · rw [if_pos hi]
                obtain ⟨l0, hl0⟩ := Finset.mem_image.mp hi.2
                have hl0_eq : (i1, ν i1 l0) = p2 := Prod.ext hi.1.symm hl0.2
                rw [Finset.sum_eq_single l0]
                · rw [if_pos hl0_eq.symm, mul_one, hst_sd, hi.1]
                  calc (Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt d : ℂ) * A i1 p2.2 * (enlQweight d A p2 : ℂ)⁻¹)
                      = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)) * (A i1 p2.2 * (enlQweight d A p2 : ℂ)⁻¹) := by ring
                    _ = A i1 p2.2 * (enlQweight d A p2 : ℂ)⁻¹ := by rw [inv_mul_cancel₀ hsd_ne, one_mul]
                · intro l _ hl
                  have hne : p2 ≠ (i1, ν i1 l) := by
                    intro heq
                    apply hl
                    apply hν_inj i1
                    have hsnd : p2.2 = ν i1 l := congrArg Prod.snd heq
                    rw [← hsnd, hl0.2]
                  simp [hne]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
              · rw [if_neg hi]
                have h0 : ∑ l : Fin d, star ((Real.sqrt d : ℂ)⁻¹ *
                    (if p2 = (i1, ν i1 l) then 1 else 0)) = 0 := by
                  refine Finset.sum_eq_zero fun l _ => ?_
                  have hne : p2 ≠ (i1, ν i1 l) := by
                    intro heq
                    apply hi
                    refine ⟨congrArg Prod.fst heq, ?_⟩
                    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, (congrArg Prod.snd heq).symm⟩
                  simp [hne]
                simp only [star_sum]
                rw [h0, zero_mul]
            · intro x _ hx
              have hleft_z : eb (st ((false, false), false, zeroAnc (Nat.clog 2 N),
                  zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p2)) x = 0 ∨
                  (∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                    eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                      zeroAnc b, Sum.inl (i1, ν i1 l)))) x = 0 := by
                by_cases hx0 : x = st ((false, false), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl p2)
                · right
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply]
                  refine Finset.sum_eq_zero fun l _ => ?_
                  simp [hx0, st_inj]
                · left; simp [eb_apply, hx0]
              rcases hleft_z with h1 | h2
              · simp [h1, eb_apply, hx, r2]
              · simp [h2]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_diagonal]
          by_cases hi : p2.1 = i1 ∧ p2.2 ∈ rowSupport ν i1
          · have hst : star (conj (A i1 p2.2)) = A i1 p2.2 := by
              rw [← Complex.star_def, star_star]
            simp [enlF, Matrix.conjTranspose_apply, hi.1, hi.2, hst]
          · simp [enlF, Matrix.conjTranspose_apply, hi]
      | inr j2 =>
          rw [circR_mulVec_inr decode hd1 hN2 hd2n ν hO0_act j2]
          have hsum : ∑ x : Qubits (AncWidth N b) × (Fin N × Fin N ⊕ Fin N),
              star ((∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl (i1, ν i1 l)))) x) *
              (∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                  zeroAnc b, Sum.inl (ν j2 l, j2)))) x = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have hleft : (∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                  eb (st ((true, false), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                    zeroAnc b, Sum.inl (i1, ν i1 l)))) x = 0 ∨
                (∑ l : Fin d, (Real.sqrt d : ℂ)⁻¹ •
                  eb (st ((false, true), false, zeroAnc (Nat.clog 2 N), zeroAnc (Nat.clog 2 N),
                    zeroAnc b, Sum.inl (ν j2 l, j2)))) x = 0 := by
              by_cases hlbl : (stateEquiv N b x).1 = (true, false)
              · right
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply]
                refine Finset.sum_eq_zero fun l _ => ?_
                have hne : x ≠ st ((false, true), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl (ν j2 l, j2)) := by
                  intro h
                  have h1 := congrArg (fun z => (stateEquiv N b z).1) h
                  rw [hlbl, st, Equiv.apply_symm_apply] at h1
                  simp at h1
                simp [hne]
              · left
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb_apply]
                refine Finset.sum_eq_zero fun l _ => ?_
                have hne : x ≠ st ((true, false), false, zeroAnc (Nat.clog 2 N),
                    zeroAnc (Nat.clog 2 N), zeroAnc b, Sum.inl (i1, ν i1 l)) := by
                  intro h
                  apply hlbl
                  have h1 := congrArg (fun z => (stateEquiv N b z).1) h
                  rw [st, Equiv.apply_symm_apply] at h1
                  exact h1
                simp [hne]
            rcases hleft with h1 | h2
            · simp [h1]
            · simp [h2]
          rw [hsum]
          simp

private lemma controlledQuery_mat_mem_unitaryGroup {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ)
    (k : Fin r) (hk : ctl k = true) (adj : Bool) (w : ℕ) (layout : I ≃ Bool × (J k × Fin w))
    (hOk : O k ∈ Matrix.unitaryGroup (J k) ℂ) :
    (FiniteOracleStep.controlledQuery k hk adj w layout).mat O ∈ Matrix.unitaryGroup I ℂ := by
  have hk' : (if adj then star (O k) else O k) ∈ Matrix.unitaryGroup (J k) ℂ := by
    cases adj
    · exact hOk
    · exact Unitary.star_mem hOk
  have hctl := controlled_mem_unitaryGroup (kronecker_one_mem_unitaryGroup w hk')
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hctl ⊢
  change ((controlled (Matrix.kronecker (if adj then star (O k) else O k)
      (1 : Matrix (Fin w) (Fin w) ℂ))).submatrix layout layout)ᴴ *
    (controlled (Matrix.kronecker (if adj then star (O k) else O k)
      (1 : Matrix (Fin w) (Fin w) ℂ))).submatrix layout layout = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hctl,
    Matrix.submatrix_one_equiv]

private lemma circTotal_isBlockEncoding {N d b w : ℕ} (decode : Qubits b → ℂ)
    (hd1 : 1 ≤ d) (hN2 : N ≤ 2 ^ Nat.clog 2 N) (hd2n : d ≤ 2 ^ Nat.clog 2 N)
    (A : Matrix (Fin N) (Fin N) ℂ)
    (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
      (OptimalQLSP.OracleRegisters N b w k) ℂ)
    (ν : Fin N → Fin d → Fin N)
    (hν_inj : ∀ j, Function.Injective (ν j))
    (hO0_unit : O 0 ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w 0) ℂ)
    (hO0_act : ∀ (j : Fin N) (l : Fin d), act (O 0) (ket2 (Nat.clog 2 N) j l) =
      ket2 (Nat.clog 2 N) j (ν j l))
    (hO1 : IsEntryOracle A decode (O 1)) :
    IsBlockEncoding (zeroAnc (AncWidth N b))
      ((circTotal N d b w decode hd1 hN2 hd2n).unitary O) 1 0 (enlM A ν) := by
  have hO1_unit : O 1 ∈ Matrix.unitaryGroup (OptimalQLSP.OracleRegisters N b w 1) ℂ := hO1.1
  have hO_sub : ∀ s ∈ circTotal N d b w decode hd1 hN2 hd2n,
      s.mat O ∈ Matrix.unitaryGroup _ ℂ := by
    have hR : ∀ s ∈ circR N d b w decode hd1 hN2 hd2n, s.mat O ∈ Matrix.unitaryGroup _ ℂ := by
      intro s hs
      simp only [circR, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (KR0 N d b hd1 hd2n).2
      · exact controlledQuery_mat_mem_unitaryGroup O 0 rfl false _ _ hO0_unit
      · exact (KR1 N b hN2).2
      · exact controlledQuery_mat_mem_unitaryGroup O 1 rfl false _ _ hO1_unit
      · exact (KR2 N d b decode).2
      · exact controlledQuery_mat_mem_unitaryGroup O 1 rfl true _ _ hO1_unit
      · exact (KR3 N b).2
    have hL : ∀ s ∈ circL N d b w hd1 hN2 hd2n, s.mat O ∈ Matrix.unitaryGroup _ ℂ := by
      intro s hs
      simp only [circL, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact (KL0 N d b hd1 hd2n).2
      · exact controlledQuery_mat_mem_unitaryGroup O 0 rfl false _ _ hO0_unit
      · exact (KL1 N b hN2).2
    intro s hs
    simp only [circTotal, List.mem_append] at hs
    rcases hs with hsR | hsL
    · exact hR s hsR
    · unfold circuitAdj at hsL
      rw [List.mem_map] at hsL
      rcases hsL with ⟨s0, hs0, rfl⟩
      rw [List.mem_reverse] at hs0
      rw [stepAdj_mat, ← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem (hL s0 hs0)
  refine ⟨circuit_unitary_mem_unitaryGroup _ hO_sub, ?_⟩
  rw [circTotal_block_eq_enlM decode hd1 hN2 hd2n A O ν hν_inj hO0_act hO1,
    Complex.ofReal_one, one_smul, sub_self]
  change ‖(0 : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ)‖ ≤ 0
  exact le_of_eq norm_zero

end Theorem5Proof

open scoped Matrix ComplexConjugate ENNReal ComplexOrder in
open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution :
    ∃ C : ℕ, ∀ (N d b w : ℕ) (decode : Qubits b → ℂ), 0 < N → 1 ≤ d → d ≤ N →
      ∃ (a : ℕ) (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
          (Qubits a × (Fin N × Fin N ⊕ Fin N))),
        matrixQueries c ≤ C ∧
        ∀ (A : Matrix (Fin N) (Fin N) ℂ) (kappa : ℝ)
          (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
            (OptimalQLSP.OracleRegisters N b w k) ℂ),
          IsUnit A → A.IsHermitian → IsSparse A d → specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
          LinearSystemAccess.IsTwoSidedSparseAccess A d decode (O 0) (O 2) (O 1) (O 3) →
          ∃ M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ,
            IsBlockEncoding (zeroAnc a) (c.unitary O) 1 0 M ∧
            specNorm M ≤ 1 ∧ IsUnit M ∧ specNorm M⁻¹ ≤ 5 * kappa * Real.sqrt d ∧
            M⁻¹.toBlocks₂₂ = (Real.sqrt d : ℂ) • A⁻¹ ∧
            ∀ bvec : Fin N → ℂ, bvec ≠ 0 →
              let v := M⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) bvec
              (1 / 3 : ℝ) * ∑ p, ‖v p‖ ^ 2 ≤ ∑ i, ‖v (Sum.inr i)‖ ^ 2 := by
  refine ⟨4, fun N d b w decode hN hd1 hdN => ?_⟩
  have hN2 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hd2n : d ≤ 2 ^ Nat.clog 2 N := le_trans hdN hN2
  refine ⟨Theorem5Proof.AncWidth N b,
    Theorem5Proof.circTotal N d b w decode hd1 hN2 hd2n,
    Theorem5Proof.matrixQueries_circTotal N d b w decode hd1 hN2 hd2n,
    fun A kappa O hA hH _hsp h1 hk haccess => ?_⟩
  have hOcol : IsColumnOracle A.transpose d (O 0) := haccess.2.2.2.1
  have hOent : IsEntryOracle A decode (O 1) := haccess.2.2.2.2.1
  have hO0_unit : O 0 ∈ Matrix.unitaryGroup _ ℂ := hOcol.1
  rcases hOcol.2 with ⟨ν, hν_inj, hν_cov, hO0_act⟩
  have hν : IsLocationFunction A ν := by
    refine ⟨hν_inj, fun i j hij => ?_⟩
    have hcov := hν_cov i j (by simpa [Matrix.transpose_apply] using hij)
    rcases hcov with ⟨l, hl⟩
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
  have hbe := Theorem5Proof.circTotal_isBlockEncoding decode hd1 hN2 hd2n A O ν
    hν_inj hO0_unit hO0_act hOent
  obtain ⟨_, hM_norm, hM_unit, hM_inv_norm, h22, hrec⟩ :=
    QAlgorithms.OptimalQLSPPaper.lemma_8_proposition_9 N d hN hd1 A ν kappa hH hA hν h1 hk
  exact ⟨enlM A ν, hbe, hM_norm, hM_unit, hM_inv_norm, h22,
    fun bvec hb => (hrec bvec hb).2⟩
