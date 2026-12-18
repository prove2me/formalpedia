-- Prove2me | solution 1 for ChoiAlmostIID.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:55:24.294392+00:00
-- url     : https://prove2.me/submissions/80a9d159-a73f-42a4-9ed4-4545026ea19f

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions
import Theorems.hex_99.hex_63.Thm_ChoiAlmostIID_lemma_1
import Theorems.hex_ba.hex_87.Thm_ChoiAlmostIID_lemma_2

open Matrix Filter Topology
open scoped ComplexOrder ENNReal Kronecker

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ExB

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma piTensor_mul' {n : ℕ} (M : Fin n → Matrix c b ℂ) (M' : Fin n → Matrix b a ℂ) :
    piTensor M * piTensor M' = piTensor (fun i => M i * M' i) := by
  ext y x
  simp only [Matrix.mul_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma piTensor_conjTranspose' {n : ℕ} (M : Fin n → Matrix c a ℂ) :
    (piTensor M)ᴴ = piTensor (fun i => (M i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, piTensor, Matrix.of_apply]
  rw [star_prod]

lemma piTensor_sum' {n : ℕ} {ι : Type} [Fintype ι] (G : Fin n → ι → Matrix c a ℂ) :
    ∑ L : Fin n → ι, piTensor (fun i => G i (L i)) = piTensor (fun i => ∑ l, G i l) := by
  ext y x
  simp only [Matrix.sum_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma piTensor_one' {n : ℕ} :
    piTensor (fun _ : Fin n => (1 : Matrix a a ℂ)) = 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma piTensor_single' {n : ℕ} (u v : Fin n → a) :
    piTensor (fun i => (Matrix.single (u i) (v i) (1 : ℂ) : Matrix a a ℂ)) =
      Matrix.single u v 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.single_apply]
  by_cases h : u = y ∧ v = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ i, ¬ (u i = y i ∧ v i = x i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tensorPowMap_single' (f : SupOp a b) (n : ℕ) (u v : Fin n → a) :
    tensorPowMap f n (Matrix.single u v 1) =
      piTensor (fun i => f (Matrix.single (u i) (v i) 1)) := by
  unfold tensorPowMap
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single v (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  simp

lemma mul_single_mul_apply' {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (K : Matrix β α ℂ) (u v : α) (y y' : β) :
    (K * Matrix.single u v (1 : ℂ) * Kᴴ) y y' = K y u * star (K y' v) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

/-- Expansion of a conjugation in matrix units. -/
lemma conj_eq_sum_single {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (P : Matrix β α ℂ) (X : Matrix α α ℂ) :
    P * X * Pᴴ = ∑ x, ∑ x', X x x' • (P * Matrix.single x x' (1 : ℂ) * Pᴴ) := by
  have hXe : X = ∑ x, ∑ x', X x x' • Matrix.single x x' (1 : ℂ) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [show P * X * Pᴴ = P * (∑ x, ∑ x', X x x' • Matrix.single x x' (1 : ℂ)) * Pᴴ from
    congrArg (fun Y => P * Y * Pᴴ) hXe]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- A Kraus representation of a map. -/
def IsKraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι] (f : SupOp α β)
    (K : ι → Matrix β α ℂ) : Prop :=
  (∀ X, f X = ∑ i, K i * X * (K i)ᴴ) ∧ ∑ i, (K i)ᴴ * K i = 1

lemma isCPTP_of_isKraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (h : IsKraus f K) : IsCPTP f :=
  ⟨{ ι := ι, K := K, complete := h.2 }, fun X => h.1 X⟩

lemma isKraus_of_isCPTP {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {f : SupOp α β}
    (h : IsCPTP f) : ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix β α ℂ), IsKraus f K := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N.ι, inferInstance, N.K, fun X => hN X, N.complete⟩

/-- Tensor powers of Kraus maps. -/
lemma isKraus_tensorPowMap {ι : Type} [Fintype ι] {f : SupOp a b} {K : ι → Matrix b a ℂ}
    (h : IsKraus f K) (n : ℕ) :
    IsKraus (tensorPowMap f n) (fun L : Fin n → ι => piTensor (fun i => K (L i))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro X
    have key : ∀ x x' : Fin n → a, piTensor (fun i => f (Matrix.single (x i) (x' i) 1)) =
        ∑ L : Fin n → ι, piTensor (fun i => K (L i)) * Matrix.single x x' (1 : ℂ) *
          (piTensor (fun i => K (L i)))ᴴ := by
      intro x x'
      simp only [h.1]
      rw [← piTensor_sum' (fun i l => K l * Matrix.single (x i) (x' i) 1 * (K l)ᴴ)]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [piTensor_conjTranspose', ← piTensor_single', piTensor_mul', piTensor_mul']
    unfold tensorPowMap
    simp only [key, Finset.smul_sum]
    simp only [conj_eq_sum_single _ X]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_comm
  · simp only [piTensor_conjTranspose', piTensor_mul']
    rw [piTensor_sum' (fun _ l => (K l)ᴴ * K l), h.2, piTensor_one']

lemma kron_sum_sum {α β γ δ ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Matrix α β ℂ)
    (B : κ → Matrix γ δ ℂ) :
    (∑ i, A i) ⊗ₖ (∑ j, B j) = ∑ p : ι × κ, A p.1 ⊗ₖ B p.2 := by
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- Tensor products of Kraus maps. -/
lemma isKraus_tensorMap {a₁ a₂ b₁ b₂ ι κ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype a₂]
    [DecidableEq a₂] [Fintype b₁] [DecidableEq b₁] [Fintype b₂] [DecidableEq b₂] [Fintype ι]
    [Fintype κ] {f : SupOp a₁ b₁} {g : SupOp a₂ b₂} {K : ι → Matrix b₁ a₁ ℂ}
    {M : κ → Matrix b₂ a₂ ℂ} (hf : IsKraus f K) (hg : IsKraus g M) :
    IsKraus (tensorMap f g) (fun p : ι × κ => K p.1 ⊗ₖ M p.2) := by
  classical
  refine ⟨?_, ?_⟩
  · intro X
    have key : ∀ x x' : a₁ × a₂, (f (Matrix.single x.1 x'.1 1)) ⊗ₖ (g (Matrix.single x.2 x'.2 1)) =
        ∑ p : ι × κ, (K p.1 ⊗ₖ M p.2) * Matrix.single x x' (1 : ℂ) * (K p.1 ⊗ₖ M p.2)ᴴ := by
      intro x x'
      rw [hf.1, hg.1, kron_sum_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
        Matrix.single_kronecker_single, mul_one]
    unfold tensorMap
    simp only [key, Finset.smul_sum]
    simp only [conj_eq_sum_single _ X]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_comm
  · simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [← kron_sum_sum (fun i => (K i)ᴴ * K i) (fun j => (M j)ᴴ * M j), hf.2, hg.2,
      Matrix.one_kronecker_one]

lemma submatrix_sum' {α β γ δ ι : Type} [Fintype ι] (A : ι → Matrix α β ℂ) (r : γ → α)
    (c : δ → β) : (∑ k, A k).submatrix r c = ∑ k, (A k).submatrix r c := by
  ext; simp [Matrix.sum_apply]

/-- Lifting a Kraus map along the site splitting. -/
lemma isKraus_liftSplit {n p q : ℕ} (h : n = p + q) {ι : Type} [Fintype ι]
    {F : SupOp ((Fin p → a) × (Fin q → a)) ((Fin p → b) × (Fin q → b))}
    {Q : ι → Matrix ((Fin p → b) × (Fin q → b)) ((Fin p → a) × (Fin q → a)) ℂ}
    (hF : IsKraus F Q) :
    IsKraus (liftSplit h F) (fun k => (Q k).submatrix (splitAt h b) (splitAt h a)) := by
  refine ⟨?_, ?_⟩
  · intro X
    unfold liftSplit
    rw [hF.1]
    rw [submatrix_sum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_submatrix]
    show (Q k * X.submatrix (splitAt h a).symm (splitAt h a).symm * (Q k)ᴴ).submatrix
        (splitAt h b) (splitAt h b) =
      (Q k).submatrix (splitAt h b) (splitAt h a) * X * (Q k)ᴴ.submatrix (splitAt h a) (splitAt h b)
    have hX : X = (X.submatrix (splitAt h a).symm (splitAt h a).symm).submatrix (splitAt h a)
        (splitAt h a) := by
      rw [Matrix.submatrix_submatrix]; simp
    conv_rhs => rw [hX]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  · simp only [Matrix.conjTranspose_submatrix]
    simp only [Matrix.submatrix_mul_equiv]
    rw [← submatrix_sum', hF.2, Matrix.submatrix_one_equiv]

lemma permMat_apply' {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n → c) :
    permMat (c := c) π x y = if y = x ∘ π then 1 else 0 := rfl

lemma permMat_conjTranspose' {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permMat (c := c) π)ᴴ = permMat π⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMat_apply']
  by_cases h : x = y ∘ π
  · rw [if_pos h, if_pos]
    · simp
    · rw [h]; funext i; simp
  · rw [if_neg h, if_neg]
    · simp
    · intro h'; apply h; rw [h']; funext i; simp

lemma permMat_mul' {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMat (c := c) σ * permMat τ = permMat (σ * τ) := by
  ext x y
  simp only [Matrix.mul_apply, permMat_apply', ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

lemma permMat_one' {n : ℕ} : permMat (c := c) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp only [permMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [h']
    rfl

lemma permMat_unitary_left {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permMat (c := c) π)ᴴ * permMat π = 1 := by
  rw [permMat_conjTranspose', permMat_mul', inv_mul_cancel, permMat_one']

lemma permMat_unitary_right {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permMat (c := c) π * (permMat π)ᴴ = 1 := by
  rw [permMat_conjTranspose', permMat_mul', mul_inv_cancel, permMat_one']

/-- The permutation-averaged mixture of a Kraus map is a Kraus map. -/
lemma isKraus_mixture {n : ℕ} {κ : Type} [Fintype κ] {F : SupOp (Fin n → a) (Fin n → b)}
    {Q : κ → Matrix (Fin n → b) (Fin n → a) ℂ} (hF : IsKraus F Q) :
    IsKraus (fun X => ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
        permConj π (F ((permMat π)ᴴ * X * permMat π)))
      (fun p : Equiv.Perm (Fin n) × κ => ((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹ •
        (permMat (c := b) p.1 * Q p.2 * (permMat (c := a) p.1)ᴴ)) := by
  have hs : star (((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹) * ((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹ =
      ((n.factorial : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hs' : ((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹ * star (((Real.sqrt n.factorial : ℝ) : ℂ)⁻¹) =
      ((n.factorial : ℂ))⁻¹ := by rw [mul_comm, hs]
  refine ⟨?_, ?_⟩
  · intro X
    beta_reduce
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [permConj, hF.1, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Finset.smul_sum, Fintype.sum_prod_type]
    have : ∀ π : Equiv.Perm (Fin n), ∑ k, permMat (c := a) π * ((Q k)ᴴ * (permMat (c := b) π)ᴴ) *
        (permMat (c := b) π * Q k * (permMat (c := a) π)ᴴ) = 1 := by
      intro π
      have e : ∀ k, permMat (c := a) π * ((Q k)ᴴ * (permMat (c := b) π)ᴴ) *
          (permMat (c := b) π * Q k * (permMat (c := a) π)ᴴ) =
          permMat (c := a) π * ((Q k)ᴴ * Q k) * (permMat (c := a) π)ᴴ := by
        intro k
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (permMat (c := b) π)ᴴ (permMat (c := b) π), permMat_unitary_left,
          Matrix.one_mul]
      simp only [e]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hF.2, Matrix.mul_one, permMat_unitary_right]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hs', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- PSD matrices factor as `R Rᴴ`. -/
lemma psd_factor {m : Type} [Fintype m] [DecidableEq m] (J : Matrix m m ℂ) (hJ : J.PosSemidef) :
    ∃ R : Matrix m m ℂ, J = R * Rᴴ := by
  set U : Matrix m m ℂ := (hJ.1.eigenvectorUnitary : Matrix m m ℂ) with hU
  have h := hJ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  have hd : (RCLike.ofReal ∘ hJ.1.eigenvalues : m → ℂ) = fun i =>
      ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) * star ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ) := by
    funext i
    simp only [Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg i)]
    rfl
  refine ⟨U * Matrix.diagonal (fun i => ((Real.sqrt (hJ.1.eigenvalues i) : ℝ) : ℂ)), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  refine h.trans ?_
  rw [hd]
  rfl

/-- Splitting a sum over strings of pairs. -/
lemma sum_pairs {n : ℕ} {α β : Type} [Fintype α] [Fintype β] {N : Type} [AddCommMonoid N]
    (F : (Fin n → α × β) → N) :
    ∑ z, F z = ∑ x : Fin n → α, ∑ y : Fin n → β, F (fun i => (x i, y i)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv
    { toFun := fun z => ((fun i => (z i).1), (fun i => (z i).2))
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun z => rfl
      right_inv := fun p => rfl } _ _ (fun z => rfl))

/-- The partial trace over the environments preserves the trace. -/
lemma trace_trEn {n : ℕ} {e : Type} [Fintype e] [DecidableEq e]
    (X : Matrix (Fin n → c × e) (Fin n → c × e) ℂ) : (trEn X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, trEn, Matrix.of_apply]
  rw [sum_pairs (fun z => X z z)]

/-- Sum over strings reindexed by a site permutation. -/
lemma sum_comp_perm {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {N : Type} [AddCommMonoid N]
    (π : Equiv.Perm (Fin n)) (F : (Fin n → α) → N) : ∑ x, F (x ∘ π) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl α)) _ _ (fun x => by
    congr 1)

lemma permConj_apply'' {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → c) (Fin n → c) ℂ)
    (y y' : Fin n → c) : permConj π X y y' = X (y ∘ π) (y' ∘ π) := by
  simp [permConj, permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul, mul_ite,
    Finset.sum_ite_eq']

lemma conj_single_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x x' : Fin n → a) :
    (permMat (c := a) π)ᴴ * Matrix.single x x' (1 : ℂ) * permMat π =
      Matrix.single (x ∘ π) (x' ∘ π) 1 := by
  ext u u'
  rw [Matrix.mul_apply, Finset.sum_eq_single x']
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [Matrix.conjTranspose_apply, permMat_apply', Matrix.single_apply, and_self,
        if_true, mul_one]
      by_cases h1 : u = x ∘ ⇑π <;> by_cases h2 : u' = x' ∘ ⇑π <;>
        simp [h1, h2, eq_comm]
    · intro s _ hs
      simp [Matrix.single_apply, Ne.symm hs]
    · simp
  · intro s' _ hs'
    rw [Matrix.mul_apply]
    simp [Matrix.single_apply, Ne.symm hs']
  · simp

lemma single_submatrix_equiv {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (u u' : α) :
    (Matrix.single u u' (1 : ℂ)).submatrix e.symm e.symm = Matrix.single (e u) (e u') 1 := by
  ext v v'
  simp only [Matrix.submatrix_apply, Matrix.single_apply]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, e.apply_symm_apply], by rw [h2, e.apply_symm_apply]⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, e.symm_apply_apply], by rw [← h2, e.symm_apply_apply]⟩

lemma tensorMap_single {a₁ a₂ b₁ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype a₂]
    [DecidableEq a₂] (f : SupOp a₁ b₁) (g : SupOp a₂ b₂) (p p' : a₁) (q q' : a₂) :
    tensorMap f g (Matrix.single (p, q) (p', q') 1) =
      f (Matrix.single p p' 1) ⊗ₖ g (Matrix.single q q' 1) := by
  unfold tensorMap
  rw [Finset.sum_eq_single (p, q) (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx])
    (by simp)]
  rw [Finset.sum_eq_single (p', q') (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx])
    (by simp)]
  simp

/-- The Choi state of the permutation-averaged mixture. -/
lemma choiSites_mixture {n : ℕ} (F : SupOp (Fin n → a) (Fin n → b)) :
    choiSites (fun X => ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
        permConj π (F ((permMat π)ᴴ * X * permMat π))) =
      ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π (choiSites F) := by
  ext z w
  simp only [choiSites, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    permConj_apply'', conj_single_perm]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm]
  rfl

/-- The Choi state of `Φ^{⊗m} ⊗ 𝒟` lifted along the site splitting. -/
lemma choiSites_liftSplit {n m r : ℕ} (h : n = m + r) (Φ : SupOp a b)
    (D : SupOp (Fin r → a) (Fin r → b)) :
    choiSites (liftSplit h (tensorMap (tensorPowMap Φ m) D)) =
      Matrix.of fun z w => (∏ i, choi Φ ((splitAt h (b × a) z).1 i) ((splitAt h (b × a) w).1 i)) *
        choiSites D ((splitAt h (b × a) z).2) ((splitAt h (b × a) w).2) := by
  ext z w
  simp only [choiSites, Matrix.of_apply, liftSplit, Matrix.submatrix_apply]
  rw [single_submatrix_equiv]
  rw [show Matrix.single ((splitAt h a) fun i => (z i).2) ((splitAt h a) fun i => (w i).2) (1 : ℂ) =
      Matrix.single (((splitAt h a) fun i => (z i).2).1, ((splitAt h a) fun i => (z i).2).2)
        (((splitAt h a) fun i => (w i).2).1, ((splitAt h a) fun i => (w i).2).2) 1 from rfl,
    tensorMap_single, tensorPowMap_single']
  simp only [Matrix.kroneckerMap_apply, piTensor, Matrix.of_apply, choi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : ((Fintype.card (Fin n → a) : ℂ))⁻¹ =
      ((Fintype.card a : ℂ))⁻¹ ^ m * ((Fintype.card (Fin r → a) : ℂ))⁻¹ := by
    subst h
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [pow_add, mul_inv, inv_pow]
  rw [hc]
  ring_nf
  rfl

lemma trEn_permConj {n : ℕ} {e : Type} [Fintype e] [DecidableEq e] (π : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → c × e) (Fin n → c × e) ℂ) :
    trEn (permConj π X) = permConj π (trEn X) := by
  ext x y
  simp only [trEn, Matrix.of_apply, permConj_apply'']
  exact sum_comp_perm π (fun z => X (fun i => ((x ∘ π) i, z i)) (fun i => ((y ∘ π) i, z i)))

lemma split_pair {n m r : ℕ} (h : n = m + r) {e : Type} (x : Fin n → c) (y : Fin n → e) :
    splitAt h (c × e) (fun i => (x i, y i)) =
      (fun i => ((splitAt h c x).1 i, (splitAt h e y).1 i),
        fun j => ((splitAt h c x).2 j, (splitAt h e y).2 j)) := rfl

/-- Partial trace of the projector onto a split product vector. -/
lemma trEn_ketBra_split {n m r : ℕ} (h : n = m + r) {e : Type} [Fintype e] [DecidableEq e]
    (θ : c × e → ℂ) (ψ : (Fin r → c × e) → ℂ) (T : Matrix c c ℂ)
    (JD : Matrix (Fin r → c) (Fin r → c) ℂ)
    (hθ : ∀ p p', ∑ x, θ (p, x) * star (θ (p', x)) = T p p')
    (hψ : ∀ u v, ∑ x : Fin r → e, ψ (fun i => (u i, x i)) * star (ψ (fun i => (v i, x i))) =
      JD u v) :
    trEn (ketBra (fun z => (∏ i, θ ((splitAt h (c × e) z).1 i)) * ψ (splitAt h (c × e) z).2)
        (fun z => (∏ i, θ ((splitAt h (c × e) z).1 i)) * ψ (splitAt h (c × e) z).2)) =
      Matrix.of fun z w => (∏ i, T ((splitAt h c z).1 i) ((splitAt h c w).1 i)) *
        JD ((splitAt h c z).2) ((splitAt h c w).2) := by
  ext x y
  simp only [trEn, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [← (splitAt h e).symm.sum_comp, Fintype.sum_prod_type]
  simp only [split_pair, Equiv.apply_symm_apply]
  have key : ∀ (u : Fin m → e) (w : Fin r → e),
      (∏ i, θ ((splitAt h c x).1 i, u i)) * ψ (fun j => ((splitAt h c x).2 j, w j)) *
        star ((∏ i, θ ((splitAt h c y).1 i, u i)) * ψ (fun j => ((splitAt h c y).2 j, w j))) =
      (∏ i, θ ((splitAt h c x).1 i, u i) * star (θ ((splitAt h c y).1 i, u i))) *
        (ψ (fun j => ((splitAt h c x).2 j, w j)) * star (ψ (fun j => ((splitAt h c y).2 j, w j)))) := by
    intro u w
    rw [star_mul', star_prod, Finset.prod_mul_distrib]
    ring
  simp only [key]
  rw [← Finset.sum_mul_sum, hψ]
  congr 1
  rw [← Fintype.prod_sum (fun i x' => θ ((splitAt h c x).1 i, x') * star (θ ((splitAt h c y).1 i, x')))]
  exact Finset.prod_congr rfl fun i _ => hθ _ _

lemma trace_kraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    (f X).trace = X.trace := by
  rw [hK.1, Matrix.trace_sum]
  simp only [Matrix.trace_mul_comm (K _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK.2, Matrix.one_mul]

/-- The Choi state of a Kraus map on `n` sites is `S Sᴴ`. -/
lemma choiSites_eq_of_kraus {n : ℕ} {ι : Type} [Fintype ι] {N : SupOp (Fin n → a) (Fin n → b)}
    {K : ι → Matrix (Fin n → b) (Fin n → a) ℂ} (hK : IsKraus N K) :
    choiSites N = (Matrix.of fun (z : Fin n → b × a) (l : ι) =>
        ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ * K l (fun i => (z i).1) (fun i => (z i).2)) *
      (Matrix.of fun (z : Fin n → b × a) (l : ι) =>
        ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ * K l (fun i => (z i).1) (fun i => (z i).2))ᴴ := by
  have hs : ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (Fin n → a) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  ext z w
  simp only [choiSites, Matrix.of_apply, hK.1, Matrix.sum_apply, mul_single_mul_apply']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hs]
  ring

lemma choiSites_psd_trace [Nonempty a] {n : ℕ} {ι : Type} [Fintype ι] {N : SupOp (Fin n → a) (Fin n → b)}
    {K : ι → Matrix (Fin n → b) (Fin n → a) ℂ} (hK : IsKraus N K) :
    (choiSites N).PosSemidef ∧ (choiSites N).trace = 1 := by
  refine ⟨by rw [choiSites_eq_of_kraus hK]; exact Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
  simp only [Matrix.trace, Matrix.diag, choiSites, Matrix.of_apply]
  rw [← Finset.mul_sum, sum_pairs (fun z => N (Matrix.single (fun i => (z i).2) (fun i => (z i).2) 1)
    (fun i => (z i).1) (fun i => (z i).1))]
  rw [Finset.sum_comm]
  have : ∀ y : Fin n → a, ∑ x : Fin n → b, N (Matrix.single y y 1) x x = 1 := by
    intro y
    have := trace_kraus hK (Matrix.single y y 1)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]
    simp [Matrix.single_apply]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- The single-site Choi state of a Kraus map is PSD with unit trace. -/
lemma choi_psd_trace [Nonempty a] {ι : Type} [Fintype ι] {Φ : SupOp a b} {K : ι → Matrix b a ℂ}
    (hK : IsKraus Φ K) : (choi Φ).PosSemidef ∧ (choi Φ).trace = 1 := by
  have hs : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card a : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hJ : choi Φ = (Matrix.of fun (p : b × a) (l : ι) =>
        ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * K l p.1 p.2) *
      (Matrix.of fun (p : b × a) (l : ι) => ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * K l p.1 p.2)ᴴ := by
    ext p p'
    simp only [choi, Matrix.of_apply, hK.1, Matrix.sum_apply, mul_single_mul_apply']
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hs]
    ring
  refine ⟨by rw [hJ]; exact Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
  simp only [Matrix.trace, Matrix.diag, choi, Matrix.of_apply]
  rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ x : a, ∑ y : b, Φ (Matrix.single x x 1) y y = 1 := by
    intro x
    have := trace_kraus hK (Matrix.single x x 1)
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]
    simp [Matrix.single_apply]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

lemma permConj_permConj {n : ℕ} (σ π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    permConj σ (permConj π X) = permConj (σ * π) X := by
  simp only [permConj, ← permMat_mul', Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma permConj_ketBra' {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → c) → ℂ) :
    permConj π (ketBra f f) = ketBra (permMat (c := c) π *ᵥ f) (permMat (c := c) π *ᵥ f) := by
  have hP : permMat (c := c) π *ᵥ f = fun x => f (x ∘ π) := by
    ext x
    simp [permMat, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']
  rw [hP]
  ext z z'
  simp only [permConj, permMat, ketBra, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  simp [ite_mul, Finset.sum_ite_eq']

lemma trEn_smul_sum {n : ℕ} {e ι : Type} [Fintype e] [DecidableEq e] [Fintype ι] (k : ℂ)
    (X : ι → Matrix (Fin n → c × e) (Fin n → c × e) ℂ) :
    trEn (k • ∑ i, X i) = k • ∑ i, trEn (X i) := by
  ext x y
  simp only [trEn, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm


/-- Kraus maps are linear in the matrix units. -/
lemma kraus_linear {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    f X = ∑ x, ∑ x', X x x' • f (Matrix.single x x' 1) := by
  simp only [hK.1, Finset.smul_sum]
  simp only [conj_eq_sum_single _ X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm


/-- Transport of defect vectors along a site map. -/
lemma defect_transport {n m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (σ : X → Y) (θY : Y → ℂ) (f : (Fin n → Y) → ℂ)
    (hf : f ∈ defectSet n m θY) :
    (fun Z : Fin n → X => f (fun i => σ (Z i))) ∈ defectSet n m (fun x => θY (σ x)) := by
  obtain ⟨k, h, π, ω, rfl⟩ := hf
  refine ⟨k, h, π, fun w => ω (fun i => σ (w i)), ?_⟩
  funext Z
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

lemma defect_transport_span {n m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (σ : X → Y) (θY : Y → ℂ) (f : (Fin n → Y) → ℂ)
    (hf : f ∈ Submodule.span ℂ (defectSet n m θY)) :
    (fun Z : Fin n → X => f (fun i => σ (Z i))) ∈
      Submodule.span ℂ (defectSet n m (fun x => θY (σ x))) := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact Submodule.subset_span (defect_transport σ θY g hg)
  | zero => exact Submodule.zero_mem _
  | add g1 g2 _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul s g _ h1 => exact Submodule.smul_mem _ s h1

/-- A Hermitian matrix whose range lies in the span of orthonormal columns is compressed by them. -/
lemma proj_decomp {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    (W : Matrix X ι ℂ) (hW : Wᴴ * W = 1) (ρ : Matrix X X ℂ) (hρH : ρ.IsHermitian)
    (hρr : ∀ w, ρ *ᵥ w ∈ Submodule.span ℂ (Set.range fun t => fun x => W x t)) :
    ρ = W * (Wᴴ * ρ * W) * Wᴴ := by
  -- `W Wᴴ` fixes the span of the columns
  have hfix : ∀ u ∈ Submodule.span ℂ (Set.range fun t => fun x => W x t), (W * Wᴴ) *ᵥ u = u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, rfl⟩ := hg
      show (W * Wᴴ) *ᵥ (fun x => W x t) = (fun x => W x t)
      have hcol : (fun x => W x t) = W *ᵥ Pi.single t 1 := by
        funext x; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_assoc, hW, Matrix.mul_one]
    | zero => exact Matrix.mulVec_zero _
    | add g1 g2 _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2]
    | smul s g _ h1 => rw [Matrix.mulVec_smul, h1]
  have hb : W * Wᴴ * ρ = ρ := by
    ext i j
    have hcolj : (fun k => ρ k j) = ρ *ᵥ Pi.single j 1 := by
      funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have := congrFun (hfix _ (hρr (Pi.single j 1))) i
    rw [← hcolj] at this
    rw [Matrix.mul_apply]
    exact this
  have hc : ρ * (W * Wᴴ) = ρ := by
    have h1 := congrArg Matrix.conjTranspose hb
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρH.eq] at h1
    exact h1
  calc ρ = W * Wᴴ * ρ * (W * Wᴴ) := by rw [hb, hc]
    _ = W * (Wᴴ * ρ * W) * Wᴴ := by simp only [Matrix.mul_assoc]

lemma vecSites_add' {n : ℕ} {c : Type} [Fintype c] (X Y : Matrix (Fin n → c) (Fin n → a) ℂ) :
    vecSites (X + Y) = vecSites X + vecSites Y := by
  funext z
  simp [vecSites, mul_add]

lemma vecSites_smul' {n : ℕ} {c : Type} [Fintype c] (s : ℂ) (X : Matrix (Fin n → c) (Fin n → a) ℂ) :
    vecSites (s • X) = s • vecSites X := by
  funext z
  simp only [vecSites, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
  ring

lemma vecSites_zero' {n : ℕ} {c : Type} [Fintype c] :
    vecSites (0 : Matrix (Fin n → c) (Fin n → a) ℂ) = 0 := by
  funext z
  simp [vecSites]

/-- Vectorization maps the span of a family into the span of the vectorized family. -/
lemma vecSites_span {n : ℕ} {c T : Type} [Fintype c] (K : T → Matrix (Fin n → c) (Fin n → a) ℂ)
    (X : Matrix (Fin n → c) (Fin n → a) ℂ) (hX : X ∈ Submodule.span ℂ (Set.range K)) :
    vecSites X ∈ Submodule.span ℂ (Set.range fun t => vecSites (K t)) := by
  induction hX using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨t, rfl⟩ := hg
    exact Submodule.subset_span ⟨t, rfl⟩
  | zero => rw [vecSites_zero']; exact Submodule.zero_mem _
  | add g1 g2 _ _ h1 h2 => rw [vecSites_add']; exact Submodule.add_mem _ h1 h2
  | smul s g _ h1 => rw [vecSites_smul']; exact Submodule.smul_mem _ s h1

end ExB

namespace P1
open ExB

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
  [Nonempty b]

/-- The regrouping `((y, x), e) ↦ ((y, e), x)`. -/
def zeta {E : Type} (p : (b × a) × E) : (b × E) × a := ((p.1.1, p.2), p.1.2)

def zetaE {E : Type} : (b × a) × E ≃ (b × E) × a where
  toFun := zeta
  invFun := fun q => ((q.1.1, q.2), q.1.2)
  left_inv := fun p => rfl
  right_inv := fun q => rfl

lemma nonempty_env {E : Type} [Fintype E] [DecidableEq E] (V : Matrix (b × E) a ℂ)
    (hV : IsIsometry V) : Nonempty E := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have h := congrFun (congrFun hV (Classical.arbitrary a)) (Classical.arbitrary a)
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [Fintype.sum_prod_type] at h
  simp at h

lemma choiSites_form {n : ℕ} {E T : Type} [Fintype E] [DecidableEq E] [Fintype T]
    (Next : SupOp (Fin n → a) (Fin n → b × E)) (β : Matrix T T ℂ)
    (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ)
    (hForm : ∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)) (Z W : Fin n → (b × E) × a) :
    choiSites Next Z W = ∑ t, ∑ t', β t t' * (vecSites (K t) Z * star (vecSites (K t') W)) := by
  have hs : ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (Fin n → a) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  simp only [choiSites, Matrix.of_apply, hForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have h1 : (K t * Matrix.single (fun i => (Z i).2) (fun i => (W i).2) (1 : ℂ) * (K t')ᴴ)
      (fun i => (Z i).1) (fun i => (W i).1) =
      K t (fun i => (Z i).1) (fun i => (Z i).2) * star (K t' (fun i => (W i).1) (fun i => (W i).2)) := by
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
      Finset.sum_ite_eq, ite_mul]
  rw [h1]
  simp only [vecSites, star_mul']
  rw [← hs]
  push_cast
  ring

/-- The backward direction of Proposition 1. -/
lemma backward (Φ : SupOp a b) (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n)
    (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsCPTP N)
    (E : Type) [Fintype E] [DecidableEq E] (VΦ : Matrix (b × E) a ℂ)
    (Next : SupOp (Fin n → a) (Fin n → b × E))
    (hSt : IsStinespring Φ VΦ) (hNx : IsCPTP Next) (hExt : IsChannelExtension Next N)
    (hCov : IsPermCovariant Next) (T : Type) [Fintype T] [DecidableEq T] (β : Matrix T T ℂ)
    (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ)
    (hK : IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) VΦ)))
    (hForm : ∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)) :
    IsChoiAlmostIID n r Φ N := by
  classical
  have : Nonempty E := nonempty_env VΦ hSt.1
  obtain ⟨ιN, _, KN, hKN⟩ := isKraus_of_isCPTP hNx
  let θ : (b × a) × E → ℂ := fun p => ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * VΦ (p.1.1, p.2) p.1.2
  let ζs : (Fin n → (b × a) × E) → (Fin n → (b × E) × a) := fun Z i => zeta (Z i)
  let ρext : Matrix (Fin n → (b × a) × E) (Fin n → (b × a) × E) ℂ :=
    (choiSites Next).submatrix ζs ζs
  have hs : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹) = ((Fintype.card a : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  refine ⟨hN, E, inferInstance, inferInstance, θ, ρext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unit vector
    show ∑ p, star (θ p) * θ p = 1
    have h1 : ∀ x, (VΦᴴ * VΦ) x x = ∑ y : b, ∑ e : E, star (VΦ (y, e) x) * VΦ (y, e) x := by
      intro x
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rfl
    have h2 : ∑ x, (VΦᴴ * VΦ) x x = Fintype.card a := by
      rw [hSt.1]; simp
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [θ, star_mul']
    have h3 : ∑ y : b, ∑ x : a, ∑ e : E, star (((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹) *
        star (VΦ (y, e) x) * (((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * VΦ (y, e) x) =
        ((Fintype.card a : ℂ))⁻¹ * ∑ x, (VΦᴴ * VΦ) x x := by
      simp only [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun e _ => ?_
      rw [← hs]; ring
    rw [h3, h2]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · -- purification of `J(Φ)`
    ext p p'
    obtain ⟨y, x⟩ := p
    obtain ⟨y', x'⟩ := p'
    simp only [WildeQIT.partialTraceRight, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, choi, θ]
    rw [hSt.2, WildeQIT.partialTraceRight]
    simp only [Matrix.of_apply, mul_single_mul_apply', Finset.mul_sum, star_mul']
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hs]; ring
  · -- density operator
    obtain ⟨hpsd, htr⟩ := choiSites_psd_trace hKN
    refine ⟨hpsd.submatrix ζs, ?_⟩
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, ρext, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) zetaE) _ _ (fun Z => rfl)
  · -- partial trace
    ext z w
    simp only [trEn, ρext, Matrix.of_apply, Matrix.submatrix_apply, choiSites]
    rw [← Finset.mul_sum]
    congr 1
    have := congrFun (congrFun (hExt (Matrix.single (fun i => (z i).2) (fun i => (w i).2) 1))
      (fun i => (z i).1)) (fun i => (w i).1)
    simp only [trEn, Matrix.of_apply] at this
    rw [← this]
    rfl
  · -- permutation invariance
    intro π
    ext Z W
    rw [permConj_apply'']
    simp only [ρext, Matrix.submatrix_apply, choiSites, Matrix.of_apply]
    congr 1
    have hsingle : Matrix.single (fun i => (ζs (Z ∘ ⇑π) i).2) (fun i => (ζs (W ∘ ⇑π) i).2) (1 : ℂ) =
        permConj π⁻¹ (Matrix.single (fun i => (ζs Z i).2) (fun i => (ζs W i).2) 1) := by
      rw [permConj, permMat_conjTranspose', inv_inv, ← permMat_conjTranspose', conj_single_perm]
      rfl
    rw [hsingle, hCov, permConj_apply'']
    congr 1
    · funext i; simp only [ζs, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · funext i; simp only [ζs, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  · -- support
    rintro v ⟨w, rfl⟩
    rw [Matrix.toLin'_apply]
    have hmemspan : ∀ t, (fun Z => vecSites (K t) (ζs Z)) ∈
        Submodule.span ℂ (defectSet n (n - r) θ) := by
      intro t
      have hKt : K t ∈ Submodule.span ℂ (opDefectSet n (n - r) VΦ) := by
        rw [← hK.2]; exact Submodule.subset_span ⟨t, rfl⟩
      have h1 := (lemma_1 VΦ hSt.1 n (n - r) hn (Nat.sub_le n r)).2.1
      have h2 : vecSites (K t) ∈ (Submodule.span ℂ (defectSet n (n - r) (vec1 VΦ)) :
          Set ((Fin n → (b × E) × a) → ℂ)) := by
        rw [← h1]; exact ⟨K t, hKt, rfl⟩
      exact defect_transport_span zeta (vec1 VΦ) (vecSites (K t)) h2
    have hexp : ρext *ᵥ w = ∑ t, ∑ t', (β t t' * ∑ W, star (vecSites (K t') (ζs W)) * w W) •
        (fun Z => vecSites (K t) (ζs Z)) := by
      funext Z
      simp only [Matrix.mulVec, dotProduct, ρext, Matrix.submatrix_apply,
        choiSites_form Next β K hForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (t : T) _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (t' : T) _ => Finset.sum_congr rfl fun W _ => ?_
      ring
    rw [hexp]
    exact Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun t' _ =>
      Submodule.smul_mem _ _ (hmemspan t)


lemma sqrt_ne_zero'' : ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt (Fintype.card a) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast this.ne'

lemma reorder3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ x, ∑ x', ∑ e, F x x' e = ∑ e, ∑ x', ∑ x, F x x' e := by
  calc ∑ x, ∑ x', ∑ e, F x x' e = ∑ x, ∑ e, ∑ x', F x x' e :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ e, ∑ x, ∑ x', F x x' e := Finset.sum_comm
    _ = ∑ e, ∑ x', ∑ x, F x x' e := Finset.sum_congr rfl fun e _ => Finset.sum_comm

/-- The Stinespring isometry built from a purification of the Choi state. -/
lemma forward_setup (Φ : SupOp a b) (hΦ : IsCPTP Φ) {E : Type} [Fintype E] [DecidableEq E]
    (θ : (b × a) × E → ℂ)
    (hθ : ∀ p p', ∑ e, θ (p, e) * star (θ (p', e)) = choi Φ p p') :
    IsStinespring Φ (Matrix.of fun (q : b × E) (x : a) =>
      ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) * θ ((q.1, x), q.2)) := by
  classical
  obtain ⟨ιΦ, _, KΦ, hKΦ⟩ := isKraus_of_isCPTP hΦ
  set s : ℂ := ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) with hsdef
  have hss : star s * s = (Fintype.card a : ℂ) := by
    rw [hsdef, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hd0 : (Fintype.card a : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set V : Matrix (b × E) a ℂ := Matrix.of fun (q : b × E) (x : a) => s * θ ((q.1, x), q.2) with hV
  refine ⟨?_, ?_⟩
  · ext x x'
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, star_mul']
    have h1 : ∀ y, ∑ e : E, star s * star (θ ((y, x), e)) * (s * θ ((y, x'), e)) =
        (Fintype.card a : ℂ) * choi Φ (y, x') (y, x) := by
      intro y
      rw [← hθ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← hss]; ring
    simp only [h1, choi, Matrix.of_apply]
    simp only [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
    have h2 := trace_kraus hKΦ (Matrix.single x' x 1)
    simp only [Matrix.trace, Matrix.diag] at h2
    rw [h2]
    simp only [Matrix.single_apply, Matrix.one_apply]
    by_cases hxx : x = x'
    · subst hxx; simp
    · rw [Finset.sum_eq_zero (fun y _ => by
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hxx (h2.trans h1.symm)), if_neg hxx]
  · intro X
    ext y y'
    have h3 : ∀ x x', Φ (Matrix.single x x' 1) y y' =
        ∑ e, V (y, e) x * star (V (y', e) x') := by
      intro x x'
      have : Φ (Matrix.single x x' 1) y y' = (Fintype.card a : ℂ) * choi Φ (y, x) (y', x') := by
        simp only [choi, Matrix.of_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
      rw [this, ← hθ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [V, Matrix.of_apply, star_mul']
      rw [← hss]; ring
    calc Φ X y y' = ∑ x, ∑ x', X x x' * Φ (Matrix.single x x' 1) y y' := by
          rw [kraus_linear hKΦ X]
          simp [Matrix.sum_apply]
      _ = ∑ x, ∑ x', ∑ e, V (y, e) x * X x x' * star (V (y', e) x') := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [h3, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e, ∑ x', ∑ x, V (y, e) x * X x x' * star (V (y', e) x') := reorder3 _
      _ = WildeQIT.partialTraceRight (V * X * Vᴴ) y y' := by
          simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Finset.sum_mul]


lemma reorder4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ x, ∑ e, ∑ y, ∑ z, F x e y z = ∑ z, ∑ y, ∑ x, ∑ e, F x e y z := by
  calc ∑ x, ∑ e, ∑ y, ∑ z, F x e y z = ∑ x, ∑ y, ∑ e, ∑ z, F x e y z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ e, ∑ z, F x e y z := Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ z, ∑ e, F x e y z :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, ∑ e, F x e y z :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ x, ∑ e, F x e y z := Finset.sum_comm

lemma reorder3' {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (F : α → β → γ → M) :
    ∑ x, ∑ x', ∑ e, F x x' e = ∑ e, ∑ x', ∑ x, F x x' e := by
  calc ∑ x, ∑ x', ∑ e, F x x' e = ∑ x, ∑ e, ∑ x', F x x' e :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ e, ∑ x, ∑ x', F x x' e := Finset.sum_comm
    _ = ∑ e, ∑ x', ∑ x, F x x' e := Finset.sum_congr rfl fun e _ => Finset.sum_comm

lemma kraus_of_coeff {T α γ : Type} [Fintype T] [DecidableEq T] [Fintype α] [DecidableEq α]
    [Fintype γ] (β Q : Matrix T T ℂ) (hQ : β = Q * Qᴴ) (K : T → Matrix γ α ℂ) :
    (∀ X : Matrix α α ℂ, ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ) =
      ∑ j, (∑ t, Q t j • K t) * X * (∑ t, Q t j • K t)ᴴ) ∧
    ∑ j, (∑ t, Q t j • K t)ᴴ * (∑ t, Q t j • K t) = ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) := by
  have hβ : ∀ t t', β t t' = ∑ j, Q t j * star (Q t' j) := by
    intro t t'
    rw [hQ, Matrix.mul_apply]
    rfl
  refine ⟨fun X => ?_, ?_⟩
  · have h1 : ∀ j, (∑ t, Q t j • K t) * X * (∑ t, Q t j • K t)ᴴ =
        ∑ t', ∑ t, (star (Q t' j) * Q t j) • (K t * X * (K t')ᴴ) := by
      intro j
      rw [Matrix.conjTranspose_sum]
      simp only [Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Finset.smul_sum]
    simp only [h1, hβ, Finset.sum_smul]
    rw [reorder3']
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  · have h1 : ∀ j, (∑ t, Q t j • K t)ᴴ * (∑ t, Q t j • K t) =
        ∑ t, ∑ t', (Q t j * star (Q t' j)) • ((K t')ᴴ * K t) := by
      intro j
      rw [Matrix.conjTranspose_sum]
      simp only [Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Finset.smul_sum]
    simp only [h1, hβ, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]

/-- The forward construction from an almost-iid extension of the Choi state. -/
lemma forward_core (Φ : SupOp a b) (hΦ : IsCPTP Φ) (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n)
    (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsCPTP N) (E : Type) [Fintype E] [DecidableEq E]
    (θ : (b × a) × E → ℂ) (ρext : Matrix (Fin n → (b × a) × E) (Fin n → (b × a) × E) ℂ)
    (hθ : ∀ p p', ∑ e, θ (p, e) * star (θ (p', e)) = choi Φ p p')
    (hρd : WildeQIT.IsDensityOperator ρext)
    (hρ : ∀ z w : Fin n → b × a,
      ∑ e : Fin n → E, ρext (fun i => (z i, e i)) (fun i => (w i, e i)) = choiSites N z w)
    (hperm : ∀ π : Equiv.Perm (Fin n), permConj π ρext = ρext)
    (hsupp : LinearMap.range (Matrix.toLin' ρext) ≤ Submodule.span ℂ (defectSet n (n - r) θ)) :
    ∃ (Next : SupOp (Fin n → a) (Fin n → b × E)),
      IsCPTP Next ∧ IsChannelExtension Next N ∧ IsPermCovariant Next ∧
      ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (β : Matrix T T ℂ)
        (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ),
        β.PosSemidef ∧ β.trace = 1 ∧
        IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r)
          (Matrix.of fun (q : b × E) (x : a) =>
            ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) * θ ((q.1, x), q.2)))) ∧
        ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) = 1 ∧
        (∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)) ∧
        (∀ t, K t ∈ opDefectSet n (n - r) (Matrix.of fun (q : b × E) (x : a) =>
            ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) * θ ((q.1, x), q.2))) := by
  classical
  obtain ⟨ιN, _, KN, hKN⟩ := isKraus_of_isCPTP hN
  set VΦ : Matrix (b × E) a ℂ := Matrix.of fun (q : b × E) (x : a) =>
      ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) * θ ((q.1, x), q.2) with hVΦdef
  have hSt : IsStinespring Φ VΦ := forward_setup Φ hΦ θ hθ
  have : Nonempty E := nonempty_env VΦ hSt.1
  obtain ⟨T, _, _, K, hKb, hKmem, _, _⟩ := lemma_2 VΦ hSt.1 n r hn hr
  have hL1 := lemma_1 VΦ hSt.1 n (n - r) hn (Nat.sub_le n r)
  have hKspan : ∀ t, K t ∈ Submodule.span ℂ (opDefectSet n (n - r) VΦ) := fun t => by
    rw [← hKb.2]; exact Submodule.subset_span ⟨t, rfl⟩
  let W : Matrix (Fin n → (b × E) × a) T ℂ := Matrix.of fun Z t => vecSites (K t) Z
  have hW : Wᴴ * W = 1 := by
    ext t t'
    have h1 := hL1.2.2 (K t) (hKspan t) (K t') (hKspan t')
    rw [hKb.1 t t'] at h1
    rw [Matrix.one_apply, ← h1]
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
      Pi.star_apply]
  let σ : (b × E) × a → (b × a) × E := fun q => ((q.1.1, q.2), q.1.2)
  let ζi : (Fin n → (b × E) × a) → (Fin n → (b × a) × E) := fun Z i => σ (Z i)
  let ρ' := ρext.submatrix ζi ζi
  have hρ'psd : ρ'.PosSemidef := hρd.1.submatrix ζi
  have hvec1 : (fun q => θ (σ q)) = vec1 VΦ := by
    funext q
    simp only [vec1, VΦ, Matrix.of_apply, σ]
    rw [← mul_assoc, inv_mul_cancel₀ sqrt_ne_zero'', one_mul]
  have hρ'r : ∀ w, ρ' *ᵥ w ∈ Submodule.span ℂ (Set.range fun t => fun Z => W Z t) := by
    intro w
    let w' : (Fin n → (b × a) × E) → ℂ := fun Y => w (fun i => (((Y i).1.1, (Y i).2), (Y i).1.2))
    have hre : ρ' *ᵥ w = fun Z => (ρext *ᵥ w') (fun i => σ (Z i)) := by
      funext Z
      simp only [Matrix.mulVec, dotProduct, ρ', Matrix.submatrix_apply]
      exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) zetaE.symm) _ _
        (fun Z' => rfl)
    have h1 : ρext *ᵥ w' ∈ Submodule.span ℂ (defectSet n (n - r) θ) := hsupp ⟨w', rfl⟩
    have h2 := defect_transport_span σ θ (ρext *ᵥ w') h1
    rw [hvec1] at h2
    have h3 : (fun Z => (ρext *ᵥ w') (fun i => σ (Z i))) ∈
        (Submodule.span ℂ (defectSet n (n - r) (vec1 VΦ)) : Set ((Fin n → (b × E) × a) → ℂ)) := h2
    rw [← hL1.2.1] at h3
    obtain ⟨X, hX, hXeq⟩ := h3
    rw [hre, ← hXeq]
    rw [← hKb.2] at hX
    exact vecSites_span K X hX
  have hdecomp := proj_decomp W hW ρ' hρ'psd.isHermitian hρ'r
  set β := Wᴴ * ρ' * W with hβdef
  have hβpsd : β.PosSemidef := hρ'psd.conjTranspose_mul_mul_same W
  have hβtr : β.trace = 1 := by
    have h1 : ρ'.trace = 1 := by
      rw [← hρd.2]
      simp only [Matrix.trace, Matrix.diag, ρ', Matrix.submatrix_apply]
      exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) zetaE.symm) _ _
        (fun Z => rfl)
    rw [← h1, hdecomp, Matrix.trace_mul_comm (W * β) Wᴴ, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  -- the key relation between `β`, `K` and `ρext`
  have hsn : ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (Fin n → a) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hdn0 : ((Fintype.card (Fin n → a) : ℂ)) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hrel : ∀ (u u' : Fin n → b × E) (x x' : Fin n → a),
      ∑ t, ∑ t', β t t' * (K t u x * star (K t' u' x')) =
        (Fintype.card (Fin n → a) : ℂ) * ρext (fun i => (((u i).1, x i), (u i).2))
          (fun i => (((u' i).1, x' i), (u' i).2)) := by
    intro u u' x x'
    have h1 : ρext (fun i => (((u i).1, x i), (u i).2)) (fun i => (((u' i).1, x' i), (u' i).2)) =
        ρ' (fun i => (u i, x i)) (fun i => (u' i, x' i)) := rfl
    rw [h1, hdecomp]
    set sn : ℂ := ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ)⁻¹ with hsn_def
    have hv : ∀ t (Z : Fin n → (b × E) × a),
        W Z t = sn * K t (fun i => (Z i).1) (fun i => (Z i).2) := fun t Z => rfl
    have hs' : (Fintype.card (Fin n → a) : ℂ) * (sn * star sn) = 1 := by
      rw [hsn_def, hsn, mul_inv_cancel₀ hdn0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hv, star_mul', Finset.sum_mul,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    linear_combination (-(β t t' * (K t u x * star (K t' u' x')))) * hs'
  let Next : SupOp (Fin n → a) (Fin n → b × E) := fun X => ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)
  have hNR : ∀ X (u u' : Fin n → b × E), Next X u u' =
      (Fintype.card (Fin n → a) : ℂ) * ∑ x, ∑ x', X x x' *
        ρext (fun i => (((u i).1, x i), (u i).2)) (fun i => (((u' i).1, x' i), (u' i).2)) := by
    intro X u u'
    have e1 : (Fintype.card (Fin n → a) : ℂ) * ∑ x, ∑ x', X x x' *
        ρext (fun i => (((u i).1, x i), (u i).2)) (fun i => (((u' i).1, x' i), (u' i).2)) =
        ∑ x, ∑ x', ∑ t, ∑ t', X x x' * (β t t' * (K t u x * star (K t' u' x'))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [mul_left_comm, ← hrel u u' x x', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
    rw [e1]
    simp only [Next, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [reorder4]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  have hρsum : ∀ x x' : Fin n → a, ∑ u : Fin n → b × E,
      ρext (fun i => (((u i).1, x i), (u i).2)) (fun i => (((u i).1, x' i), (u i).2)) =
        ∑ y : Fin n → b, choiSites N (fun i => (y i, x i)) (fun i => (y i, x' i)) := by
    intro x x'
    rw [sum_pairs]
    exact Finset.sum_congr rfl fun y _ => hρ (fun i => (y i, x i)) (fun i => (y i, x' i))
  have hCC : ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) = 1 := by
    ext x' x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum]
    have e1 : ∑ t, ∑ t', ∑ u, β t t' * (star (K t' u x') * K t u x) =
        ∑ u, ∑ t, ∑ t', β t t' * (K t u x * star (K t' u x')) := by
      rw [reorder3']
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [e1]
    simp only [hrel]
    rw [← Finset.mul_sum, hρsum x x']
    simp only [choiSites, Matrix.of_apply, Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hdn0,
      one_mul]
    have h2 := trace_kraus hKN (Matrix.single x x' 1)
    simp only [Matrix.trace, Matrix.diag] at h2
    calc ∑ y : Fin n → b, N (Matrix.single (fun i => (y i, x i).2) (fun i => (y i, x' i).2) 1)
          (fun i => (y i, x i).1) (fun i => (y i, x' i).1)
        = ∑ y, N (Matrix.single x x' 1) y y := rfl
      _ = ∑ y, (Matrix.single x x' (1 : ℂ)) y y := h2
      _ = (1 : Matrix (Fin n → a) (Fin n → a) ℂ) x' x := by
          rw [Matrix.one_apply]
          by_cases hxx : x = x'
          · subst hxx
            rw [if_pos rfl, Finset.sum_eq_single x]
            · simp
            · intro y _ hy; simp [Matrix.single_apply, Ne.symm hy]
            · simp
          · rw [if_neg (Ne.symm hxx)]
            refine Finset.sum_eq_zero fun y _ => ?_
            rw [Matrix.single_apply, if_neg]
            rintro ⟨h1, h2⟩
            exact hxx (h1.trans h2.symm)
  obtain ⟨Q, hQ⟩ := psd_factor β hβpsd
  have hk := kraus_of_coeff β Q hQ K
  have hcptp : IsCPTP Next :=
    isCPTP_of_isKraus (K := fun j => ∑ t, Q t j • K t) ⟨fun X => hk.1 X, hk.2.trans hCC⟩
  have hext : IsChannelExtension Next N := by
    intro X
    ext y y'
    simp only [trEn, Matrix.of_apply, hNR]
    rw [kraus_linear hKN X]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    have e1 : ∑ e : Fin n → E, ∑ x, ∑ x', X x x' * ρext (fun i => ((y i, x i), e i))
        (fun i => ((y' i, x' i), e i)) =
        ∑ x, ∑ x', X x x' * ∑ e : Fin n → E, ρext (fun i => ((y i, x i), e i))
          (fun i => ((y' i, x' i), e i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [hρ (fun i => (y i, x i)) (fun i => (y' i, x' i))]
    simp only [choiSites, Matrix.of_apply]
    rw [mul_left_comm, mul_inv_cancel_left₀ hdn0]
  have hcov : IsPermCovariant Next := by
    intro π X
    ext u u'
    rw [permConj_apply'', hNR, hNR]
    congr 1
    have hinv : ∀ Y Y' : Fin n → (b × a) × E, ρext (Y ∘ π) (Y' ∘ π) = ρext Y Y' := by
      intro Y Y'
      have := congrFun (congrFun (hperm π) Y) Y'
      rwa [permConj_apply''] at this
    let A : (Fin n → b × E) → (Fin n → a) → Fin n → (b × a) × E := fun u x i =>
      (((u i).1, x i), (u i).2)
    let G : (Fin n → a) → (Fin n → a) → ℂ := fun x x' =>
      X x x' * ρext (A u (x ∘ ⇑π⁻¹)) (A u' (x' ∘ ⇑π⁻¹))
    have hL : ∀ x x', permConj π X x x' * ρext (A u x) (A u' x') = G (x ∘ π) (x' ∘ π) := by
      intro x x'
      rw [permConj_apply'']
      simp only [G]
      congr 2
      · funext i; simp [A]
      · funext i; simp [A]
    have hR : ∀ x x', X x x' * ρext (A (u ∘ π) x) (A (u' ∘ π) x') = G x x' := by
      intro x x'
      simp only [G]
      rw [← hinv (A u (x ∘ ⇑π⁻¹)) (A u' (x' ∘ ⇑π⁻¹))]
      congr 2
      · funext i; simp [A]
      · funext i; simp [A]
    calc ∑ x, ∑ x', permConj π X x x' * ρext (A u x) (A u' x')
        = ∑ x, ∑ x', G (x ∘ π) (x' ∘ π) := by simp only [hL]
      _ = ∑ x, ∑ x', G x x' := by
          rw [sum_comp_perm π (fun x => ∑ x', G x (x' ∘ π))]
          exact Finset.sum_congr rfl fun x _ => sum_comp_perm π (G x)
      _ = ∑ x, ∑ x', X x x' * ρext (A (u ∘ π) x) (A (u' ∘ π) x') := by simp only [hR]
  exact ⟨Next, hcptp, hext, hcov, T, inferInstance,
    inferInstance, β, K, hβpsd, hβtr, hKb, hCC, fun X => rfl, hKmem⟩

end P1


namespace C1
open ExB

variable {P E E0 ι : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  [Fintype E0] [DecidableEq E0] [Fintype ι] [DecidableEq ι]

/-- The site operator `1_P ⊗ M_k`. -/
def envSite (M : ι → Matrix E E0 ℂ) (k : ι) : Matrix (P × E) (P × E0) ℂ :=
  Matrix.of fun q q' => (if q.1 = q'.1 then 1 else 0) * M k q.2 q'.2

lemma prod_ite_eq_fun' {n : ℕ} {α : Type} [DecidableEq α] (f g : Fin n → α) :
    ∏ i, (if f i = g i then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma envPow_mulVec (M : ι → Matrix E E0 ℂ) {n : ℕ} (κ : Fin n → ι)
    (v : (Fin n → P × E0) → ℂ) (Z : Fin n → P × E) :
    (piTensor (fun i => envSite (P := P) M (κ i)) *ᵥ v) Z =
      ∑ f : Fin n → E0, (∏ i, M (κ i) (Z i).2 (f i)) * v (fun i => ((Z i).1, f i)) := by
  simp only [Matrix.mulVec, dotProduct, piTensor, Matrix.of_apply, envSite]
  rw [sum_pairs]
  simp only [Finset.prod_mul_distrib, prod_ite_eq_fun']
  rw [Finset.sum_eq_single (fun i => (Z i).1)]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg (fun h => hy h.symm)]
    simp
  · simp

lemma envPow_star_sum (M : ι → Matrix E E0 ℂ) {n : ℕ} (κ : Fin n → ι)
    (G : (Fin n → P × E0) → ℂ) (Z : Fin n → P × E) :
    ∑ Y, star (piTensor (fun i => envSite (P := P) M (κ i)) Z Y) * G Y =
      ∑ f : Fin n → E0, (∏ i, star (M (κ i) (Z i).2 (f i))) * G (fun i => ((Z i).1, f i)) := by
  have h := envPow_mulVec (P := P) M κ (fun Y => star (G Y)) Z
  simp only [Matrix.mulVec, dotProduct] at h
  have h2 := congrArg star h
  simp only [star_sum, star_mul', star_star, star_prod] at h2
  exact h2

lemma envPow_conj_apply (M : ι → Matrix E E0 ℂ) {n : ℕ} (κ : Fin n → ι)
    (X : Matrix (Fin n → P × E0) (Fin n → P × E0) ℂ) (Z Z' : Fin n → P × E) :
    (piTensor (fun i => envSite (P := P) M (κ i)) * X *
      (piTensor (fun i => envSite (P := P) M (κ i)))ᴴ) Z Z' =
      ∑ f : Fin n → E0, ∑ f' : Fin n → E0, (∏ i, M (κ i) (Z i).2 (f i)) *
        (∏ i, star (M (κ i) (Z' i).2 (f' i))) *
        X (fun i => ((Z i).1, f i)) (fun i => ((Z' i).1, f' i)) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  have h1 : ∀ Y', (piTensor (fun i => envSite (P := P) M (κ i)) * X) Z Y' =
      ∑ f : Fin n → E0, (∏ i, M (κ i) (Z i).2 (f i)) * X (fun i => ((Z i).1, f i)) Y' := by
    intro Y'
    rw [Matrix.mul_apply]
    exact envPow_mulVec (P := P) M κ (fun Y => X Y Y') Z
  simp only [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h2 := envPow_star_sum (P := P) M κ (fun Y' => X (fun i => ((Z i).1, f i)) Y') Z'
  calc ∑ Y', (∏ i, M (κ i) (Z i).2 (f i)) * X (fun i => ((Z i).1, f i)) Y' *
        star (piTensor (fun i => envSite (P := P) M (κ i)) Z' Y')
      = (∏ i, M (κ i) (Z i).2 (f i)) * ∑ Y', star (piTensor (fun i => envSite (P := P) M (κ i)) Z' Y') *
          X (fun i => ((Z i).1, f i)) Y' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Y' _ => by ring
    _ = _ := by rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun f' _ => by ring

/-- Site permutations commute with tensor products of site operators, up to relabeling. -/
lemma envPow_perm (M : ι → Matrix E E0 ℂ) {n : ℕ} (κ : Fin n → ι) (π : Equiv.Perm (Fin n)) :
    permMat (c := P × E) π * piTensor (fun i => envSite (P := P) M (κ i)) =
      piTensor (fun i => envSite (P := P) M ((κ ∘ π.symm) i)) * permMat (c := P × E0) π := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [permMat_apply', ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (z ∘ π.symm)]
  · rw [if_pos (by funext i; simp)]
    simp only [piTensor, Matrix.of_apply, Function.comp_apply]
    rw [← Equiv.prod_comp π (fun i => envSite (P := P) M (κ (π.symm i)) (x i) (z (π.symm i)))]
    simp only [Equiv.symm_apply_apply]
  · intro w _ hw
    rw [if_neg]
    intro h
    apply hw
    rw [h]
    funext i
    simp
  · simp


lemma env_trEn (M : ι → Matrix E E0 ℂ) (hM : ∑ k, (M k)ᴴ * M k = 1) {n : ℕ}
    (ρ0 : Matrix (Fin n → P × E0) (Fin n → P × E0) ℂ) :
    trEn (∑ κ : Fin n → ι, piTensor (fun i => envSite (P := P) M (κ i)) * ρ0 *
      (piTensor (fun i => envSite (P := P) M (κ i)))ᴴ) = trEn ρ0 := by
  ext z w
  simp only [trEn, Matrix.of_apply, Matrix.sum_apply, envPow_conj_apply]
  have hfac : ∀ f f' : Fin n → E0, ∑ e : Fin n → E, ∑ κ : Fin n → ι,
      (∏ i, M (κ i) (e i) (f i)) * (∏ i, star (M (κ i) (e i) (f' i))) =
        if f' = f then 1 else 0 := by
    intro f f'
    rw [Finset.sum_comm]
    simp only [← Finset.prod_mul_distrib]
    have h1 : ∀ κ : Fin n → ι, ∑ e : Fin n → E, ∏ i, M (κ i) (e i) (f i) * star (M (κ i) (e i) (f' i)) =
        ∏ i, ∑ e : E, M (κ i) e (f i) * star (M (κ i) e (f' i)) := fun κ =>
      (Fintype.prod_sum (fun i e => M (κ i) e (f i) * star (M (κ i) e (f' i)))).symm
    simp only [h1]
    rw [← Fintype.prod_sum (fun i k => ∑ e : E, M k e (f i) * star (M k e (f' i)))]
    have h2 : ∀ i, ∑ k, ∑ e : E, M k e (f i) * star (M k e (f' i)) =
        if f' i = f i then 1 else 0 := by
      intro i
      have := congrFun (congrFun hM (f' i)) (f i)
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => mul_comm _ _
    simp only [h2]
    exact prod_ite_eq_fun' f' f
  rw [P1.reorder4, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single f]
  · simp only [← Finset.sum_mul]
    rw [hfac f f, if_pos rfl, one_mul]
  · intro f' _ hf'
    simp only [← Finset.sum_mul]
    rw [hfac f f', if_neg hf', zero_mul]
  · simp

/-- Positions of the two blocks of the site splitting. -/
def idx1 {n m k : ℕ} (h : n = m + k) (j : Fin m) : Fin n := (finCongr h).symm (Fin.castAdd k j)

def idx2 {n m k : ℕ} (h : n = m + k) (l : Fin k) : Fin n := (finCongr h).symm (Fin.natAdd m l)

lemma prod_splitAt' {n m r : ℕ} (h : n = m + r) (F : Fin n → ℂ) :
    ∏ i, F i = (∏ j, F (idx1 h j)) * ∏ k, F (idx2 h k) := by
  subst h
  rw [Fin.prod_univ_add]
  rfl

lemma envPow_mulVec_split (M : ι → Matrix E E0 ℂ) {n m k : ℕ} (h : n = m + k) (κ : Fin n → ι)
    (θ0 : P × E0 → ℂ) (ω : (Fin k → P × E0) → ℂ) (Z : Fin n → P × E) :
    (piTensor (fun i => envSite (P := P) M (κ i)) *ᵥ
      (fun Y => (∏ j, θ0 ((splitAt h (P × E0) Y).1 j)) * ω (splitAt h (P × E0) Y).2)) Z =
      (∏ j, ∑ f, M (κ (idx1 h j)) ((splitAt h (P × E) Z).1 j).2 f *
          θ0 (((splitAt h (P × E) Z).1 j).1, f)) *
        (piTensor (fun l => envSite (P := P) M (κ (idx2 h l))) *ᵥ ω) ((splitAt h (P × E) Z).2) := by
  rw [envPow_mulVec, envPow_mulVec]
  rw [← (splitAt h E0).symm.sum_comp, Fintype.sum_prod_type]
  have hR : ∀ f : Fin n → E0, ∏ i, M (κ i) (Z i).2 (f i) =
      (∏ j, M (κ (idx1 h j)) ((splitAt h (P × E) Z).1 j).2 ((splitAt h E0 f).1 j)) *
        ∏ l, M (κ (idx2 h l)) ((splitAt h (P × E) Z).2 l).2 ((splitAt h E0 f).2 l) :=
    fun f => prod_splitAt' h (fun i => M (κ i) (Z i).2 (f i))
  simp only [hR, Equiv.apply_symm_apply]
  have hS : ∀ f : Fin n → E0, (splitAt h (P × E0) (fun i => ((Z i).1, f i))).1 =
      fun j => (((splitAt h (P × E) Z).1 j).1, (splitAt h E0 f).1 j) := fun f => rfl
  have hS2 : ∀ f : Fin n → E0, (splitAt h (P × E0) (fun i => ((Z i).1, f i))).2 =
      fun l => (((splitAt h (P × E) Z).2 l).1, (splitAt h E0 f).2 l) := fun f => rfl
  simp only [hS, hS2, Equiv.apply_symm_apply]
  rw [Fintype.prod_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The environment map sends defect vectors of `θ0` to the span of defect vectors of `θ`. -/
lemma env_support (M : ι → Matrix E E0 ℂ) {n m : ℕ} (θ0 : P × E0 → ℂ) (θ : P × E → ℂ) (k0 : ι)
    (hθ : ∀ k p e, ∑ f, M k e f * θ0 (p, f) = if k = k0 then θ (p, e) else 0)
    (κ : Fin n → ι) (v : (Fin n → P × E0) → ℂ) (hv : v ∈ Submodule.span ℂ (defectSet n m θ0)) :
    piTensor (fun i => envSite (P := P) M (κ i)) *ᵥ v ∈ Submodule.span ℂ (defectSet n m θ) := by
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, h, π, ω, rfl⟩ := hg
    have hcomm : piTensor (fun i => envSite (P := P) M (κ i)) * permMat (c := P × E0) π =
        permMat (c := P × E) π * piTensor (fun i => envSite (P := P) M ((κ ∘ π) i)) := by
      rw [envPow_perm M (κ ∘ π) π]
      congr 2
      funext i
      simp
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    by_cases hall : ∀ j, (κ ∘ π) (idx1 h j) = k0
    · refine Submodule.subset_span ⟨k, h, π,
        piTensor (fun l => envSite (P := P) M ((κ ∘ π) (idx2 h l))) *ᵥ ω, ?_⟩
      congr 1
      funext Z
      rw [envPow_mulVec_split M h (κ ∘ π) θ0 ω Z]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hθ, if_pos (hall j)]
    · push Not at hall
      obtain ⟨j0, hj0⟩ := hall
      have hzero : (piTensor (fun i => envSite (P := P) M ((κ ∘ π) i)) *ᵥ
          (fun Y => (∏ j, θ0 ((splitAt h (P × E0) Y).1 j)) * ω (splitAt h (P × E0) Y).2)) = 0 := by
        funext Z
        rw [envPow_mulVec_split M h (κ ∘ π) θ0 ω Z]
        rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hθ, if_neg hj0])]
        simp
      rw [hzero, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx


lemma purif_rel {Pt E1 E2 : Type} [Fintype Pt] [DecidableEq Pt] [Fintype E1] [DecidableEq E1]
    [Fintype E2] [DecidableEq E2] (Θ : Matrix Pt E1 ℂ) (Θ0 : Matrix Pt E2 ℂ)
    (h : Θ * Θᴴ = Θ0 * Θ0ᴴ) (hrank : (Θ * Θᴴ).rank = Fintype.card E1) :
    ∃ V : Matrix E1 E2 ℂ, V * Vᴴ = 1 ∧ Θ0 = Θ * V := by
  set G := Θᴴ * Θ with hG
  have hGrank : G.rank = Fintype.card E1 := by
    rw [hG, Matrix.rank_conjTranspose_mul_self, ← Matrix.rank_self_mul_conjTranspose, hrank]
  have hGunit : IsUnit G := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    have htop : LinearMap.range G.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card]
      exact hGrank
    intro v
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop v
    exact ⟨w, hw⟩
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hGunit
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  have hGinv' : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  have hGH : Gᴴ = G := by
    rw [hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hGinvH : (G⁻¹)ᴴ = G⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hGH]
  set V := G⁻¹ * Θᴴ * Θ0 with hV
  have hVH : Vᴴ = Θ0ᴴ * Θ * G⁻¹ := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hGinvH, Matrix.mul_assoc]
  have hVV : V * Vᴴ = 1 := by
    rw [hVH, hV]
    calc G⁻¹ * Θᴴ * Θ0 * (Θ0ᴴ * Θ * G⁻¹) = G⁻¹ * Θᴴ * (Θ0 * Θ0ᴴ) * Θ * G⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = G⁻¹ * (Θᴴ * Θ) * (Θᴴ * Θ) * G⁻¹ := by rw [← h]; simp only [Matrix.mul_assoc]
      _ = (G⁻¹ * G) * (G * G⁻¹) := by rw [← hG]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hGinv, hGinv', Matrix.one_mul]
  refine ⟨V, hVV, ?_⟩
  have e1 : Θ0 * Vᴴ * Θᴴ = Θ * Θᴴ := by
    rw [hVH]
    calc Θ0 * (Θ0ᴴ * Θ * G⁻¹) * Θᴴ = (Θ0 * Θ0ᴴ) * Θ * G⁻¹ * Θᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Θ * (Θᴴ * Θ) * G⁻¹ * Θᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
      _ = Θ * (G * G⁻¹) * Θᴴ := by rw [← hG]; simp only [Matrix.mul_assoc]
      _ = Θ * Θᴴ := by rw [hGinv', Matrix.mul_one]
  have e2 : Θ * V * Θ0ᴴ = Θ * Θᴴ := by
    rw [hV]
    calc Θ * (G⁻¹ * Θᴴ * Θ0) * Θ0ᴴ = Θ * G⁻¹ * Θᴴ * (Θ0 * Θ0ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Θ * G⁻¹ * (Θᴴ * Θ) * Θᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
      _ = Θ * (G⁻¹ * G) * Θᴴ := by rw [← hG]; simp only [Matrix.mul_assoc]
      _ = Θ * Θᴴ := by rw [hGinv, Matrix.mul_one]
  have e3 : Θ * V * (Vᴴ * Θᴴ) = Θ * Θᴴ := by
    rw [Matrix.mul_assoc Θ V, ← Matrix.mul_assoc V, hVV, Matrix.one_mul]
  have hX : (Θ0 - Θ * V) * (Θ0 - Θ * V)ᴴ = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, ← Matrix.mul_assoc Θ0 Vᴴ, e1, e2, e3, ← h]
    abel
  exact (sub_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp hX)).symm ▸ rfl

end C1

open P1 C1 ExB in
/-- Corollary 1, p. 11 (fixed Stinespring representation): for `Φ ∈ CPTP(A, B)` and an arbitrary
fixed minimal Stinespring isometry `V_Φ ∈ ℒ(A, BE)` (40), every `(n r)`-Choi-almost-iid channel
`𝒩` along `Φ` has an extension channel `𝒩_{A^n → B^nE^n}` with this `E` and the operator
decomposition of Proposition 1 with this `V_Φ`: permutation covariant, `β` PSD of unit trace,
an `⟨·,·⟩_nHS`-orthonormal basis `{K_t}` of `span 𝒦(A^n → B^nE^n, V_Φ^{⊗(n−r)})` with every
`K_t ∈ 𝒦`, and (24), (25). -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    {E : Type} [Fintype E] [DecidableEq E] (VΦ : Matrix (b × E) a ℂ)
    (hV : IsMinimalStinespring Φ VΦ) (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n)
    (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsChoiAlmostIID n r Φ N) :
    ∃ Next : SupOp (Fin n → a) (Fin n → b × E),
      IsCPTP Next ∧ IsChannelExtension Next N ∧ IsPermCovariant Next ∧
      ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (β : Matrix T T ℂ)
        (K : T → Matrix (Fin n → b × E) (Fin n → a) ℂ),
        β.PosSemidef ∧ β.trace = 1 ∧
        IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) VΦ)) ∧
        ∑ t, ∑ t', β t t' • ((K t')ᴴ * K t) = 1 ∧
        (∀ X, Next X = ∑ t, ∑ t', β t t' • (K t * X * (K t')ᴴ)) ∧
        (∀ t, K t ∈ opDefectSet n (n - r) VΦ) := by
  classical
  obtain ⟨hNc, E0, _, _, θ0, ρ0, hθ0u, hθ0tr, hρ0d, hρ0tr, hperm0, hsupp0⟩ := hN
  have hNE : Nonempty E := P1.nonempty_env VΦ hV.1.1
  set sd : ℂ := ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) with hsd
  have hs : sd⁻¹ * star sd⁻¹ = ((Fintype.card a : ℂ))⁻¹ := by
    rw [hsd, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  let θ : (b × a) × E → ℂ := fun p => sd⁻¹ * VΦ (p.1.1, p.2) p.1.2
  have hθ : ∀ p p', ∑ e, θ (p, e) * star (θ (p', e)) = choi Φ p p' := by
    rintro ⟨y, x⟩ ⟨y', x'⟩
    simp only [choi, Matrix.of_apply, θ]
    rw [hV.1.2, WildeQIT.partialTraceRight]
    simp only [Matrix.of_apply, mul_single_mul_apply', Finset.mul_sum, star_mul']
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hs]; ring
  have hθ0 : ∀ p p', ∑ f, θ0 (p, f) * star (θ0 (p', f)) = choi Φ p p' := by
    intro p p'
    have := congrFun (congrFun hθ0tr p) p'
    simpa [WildeQIT.partialTraceRight, ketBra, Matrix.vecMulVec_apply] using this
  let Θ : Matrix (b × a) E ℂ := Matrix.of fun p e => θ (p, e)
  let Θ0 : Matrix (b × a) E0 ℂ := Matrix.of fun p f => θ0 (p, f)
  have hΘ : Θ * Θᴴ = choi Φ := by
    ext p p'
    rw [← hθ p p']
    simp [Θ, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hΘ0 : Θ0 * Θ0ᴴ = choi Φ := by
    ext p p'
    rw [← hθ0 p p']
    simp [Θ0, Matrix.mul_apply, Matrix.conjTranspose_apply]
  obtain ⟨V, hVV, hΘV⟩ := purif_rel Θ Θ0 (hΘ.trans hΘ0.symm) (by rw [hΘ]; exact hV.2.symm)
  have hθ0V : ∀ p f, θ0 (p, f) = ∑ e, θ (p, e) * V e f := by
    intro p f
    have := congrFun (congrFun hΘV p) f
    simpa [Θ, Θ0, Matrix.mul_apply] using this
  let U : Matrix E0 E ℂ := Vᵀ
  let R : Matrix E0 E0 ℂ := 1 - U * Uᴴ
  have hUU : Uᴴ * U = 1 := by
    ext e e'
    have := congrFun (congrFun hVV e') e
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U,
      Matrix.transpose_apply] at this ⊢
    calc ∑ j, star (V e j) * V e' j = ∑ j, V e' j * star (V e j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = if e' = e then 1 else 0 := this
      _ = if e = e' then 1 else 0 := by by_cases h : e = e' <;> simp [h, eq_comm]
  have hRH : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hRU : Rᴴ * U = 0 := by
    rw [hRH]
    simp only [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one, sub_self]
  have hRR : R * Rᴴ = R := by
    rw [hRH]
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc U Uᴴ (U * Uᴴ), ← Matrix.mul_assoc Uᴴ U Uᴴ, hUU, Matrix.one_mul]
    abel
  obtain e_s : E := Classical.arbitrary E
  let M : Option E0 → Matrix E E0 ℂ := fun k => match k with
    | none => Uᴴ
    | some j => Matrix.of fun e f => (if e = e_s then 1 else 0) * star (R f j)
  have hM : ∑ k, (M k)ᴴ * M k = 1 := by
    rw [Fintype.sum_option]
    have h1 : ∑ j, (M (some j))ᴴ * M (some j) = R * Rᴴ := by
      ext f f'
      simp only [M, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single e_s]
      · simp [star_mul']
      · intro e _ he; simp [he]
      · simp
    rw [h1, hRR]
    show (Uᴴ)ᴴ * Uᴴ + R = 1
    rw [Matrix.conjTranspose_conjTranspose]
    simp only [R]
    abel
  have hMθ : ∀ k p e, ∑ f, M k e f * θ0 (p, f) = if k = none then θ (p, e) else 0 := by
    intro k p e
    simp only [hθ0V, Finset.mul_sum]
    rw [Finset.sum_comm]
    rcases k with _ | j
    · rw [if_pos rfl]
      have : ∀ e', ∑ f, M none e f * (θ (p, e') * V e' f) = θ (p, e') * (if e' = e then 1 else 0) := by
        intro e'
        have h2 := congrFun (congrFun hVV e') e
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h2
        rw [← h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [M, U, Matrix.conjTranspose_apply, Matrix.transpose_apply]
        ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg (by simp)]
      refine Finset.sum_eq_zero fun e' _ => ?_
      have h2 := congrFun (congrFun hRU j) e'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, U,
        Matrix.transpose_apply] at h2
      simp only [M, Matrix.of_apply]
      calc ∑ f, (if e = e_s then 1 else 0) * star (R f j) * (θ (p, e') * V e' f)
          = (if e = e_s then 1 else 0) * θ (p, e') * ∑ f, star (R f j) * V e' f := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
        _ = 0 := by rw [h2, mul_zero]
  let Mk : (Fin n → Option E0) → Matrix (Fin n → (b × a) × E) (Fin n → (b × a) × E0) ℂ :=
    fun κ => piTensor (fun i => envSite (P := b × a) M (κ i))
  let ρext : Matrix (Fin n → (b × a) × E) (Fin n → (b × a) × E) ℂ :=
    ∑ κ : Fin n → Option E0, Mk κ * ρ0 * (Mk κ)ᴴ
  have htr : trEn ρext = trEn ρ0 := env_trEn M hM ρ0
  have hρd : WildeQIT.IsDensityOperator ρext := by
    refine ⟨Matrix.posSemidef_sum _ fun κ _ => hρ0d.1.mul_mul_conjTranspose_same _, ?_⟩
    rw [← trace_trEn, htr, trace_trEn]
    exact hρ0d.2
  have hρ : ∀ z w : Fin n → b × a,
      ∑ e : Fin n → E, ρext (fun i => (z i, e i)) (fun i => (w i, e i)) = choiSites N z w := by
    intro z w
    have := congrFun (congrFun (htr.trans hρ0tr) z) w
    simpa [trEn] using this
  have hpermx : ∀ π : Equiv.Perm (Fin n), permConj π ρext = ρext := by
    intro π
    simp only [ρext, permConj, Matrix.mul_sum, Matrix.sum_mul]
    have key : ∀ κ : Fin n → Option E0,
        permMat π * (Mk κ * ρ0 * (Mk κ)ᴴ) * (permMat π)ᴴ =
          Mk (κ ∘ π.symm) * ρ0 * (Mk (κ ∘ π.symm))ᴴ := by
      intro κ
      have hc : permMat (c := (b × a) × E) π * Mk κ = Mk (κ ∘ π.symm) * permMat (c := (b × a) × E0) π :=
        envPow_perm (P := b × a) M κ π
      have hc' : (Mk κ)ᴴ * (permMat (c := (b × a) × E) π)ᴴ =
          (permMat (c := (b × a) × E0) π)ᴴ * (Mk (κ ∘ π.symm))ᴴ := by
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul]
        exact congrArg Matrix.conjTranspose hc
      have h0 : permMat (c := (b × a) × E0) π * ρ0 * (permMat (c := (b × a) × E0) π)ᴴ = ρ0 :=
        hperm0 π
      calc permMat (c := (b × a) × E) π * (Mk κ * ρ0 * (Mk κ)ᴴ) * (permMat (c := (b × a) × E) π)ᴴ
          = (permMat (c := (b × a) × E) π * Mk κ) * ρ0 *
            ((Mk κ)ᴴ * (permMat (c := (b × a) × E) π)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (Mk (κ ∘ π.symm) * permMat (c := (b × a) × E0) π) * ρ0 *
            ((permMat (c := (b × a) × E0) π)ᴴ * (Mk (κ ∘ π.symm))ᴴ) := by
            rw [hc, hc']
        _ = Mk (κ ∘ π.symm) * (permMat (c := (b × a) × E0) π * ρ0 *
            (permMat (c := (b × a) × E0) π)ᴴ) * (Mk (κ ∘ π.symm))ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h0]
    simp only [key]
    exact sum_comp_perm π.symm (fun κ => Mk κ * ρ0 * (Mk κ)ᴴ)
  have hsuppx : LinearMap.range (Matrix.toLin' ρext) ≤
      Submodule.span ℂ (defectSet n (n - r) θ) := by
    rintro v ⟨w, rfl⟩
    rw [Matrix.toLin'_apply]
    simp only [ρext, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun κ _ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact env_support M θ0 θ none hMθ κ _ (hsupp0 ⟨_, rfl⟩)
  obtain ⟨Next, h1, h2, h3, T, _, _, β, K, h4, h5, h6, h7, h8, h9⟩ :=
    P1.forward_core Φ hΦ n r hn hr N hNc E θ ρext hθ hρd hρ hpermx hsuppx
  have hVeq : (Matrix.of fun (q : b × E) (x : a) =>
      ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) * θ ((q.1, x), q.2)) = VΦ := by
    ext q x
    simp only [Matrix.of_apply, θ]
    rw [← mul_assoc, mul_inv_cancel₀ P1.sqrt_ne_zero'', one_mul]
  rw [hVeq] at h6 h9
  exact ⟨Next, h1, h2, h3, T, inferInstance, inferInstance, β, K, h4, h5, h6, h7, h8, h9⟩

