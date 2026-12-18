-- Prove2me | solution 1 for ChoiAlmostIID.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:03:16.124361+00:00
-- url     : https://prove2.me/submissions/bc610fd6-7931-4d91-b27b-34d21d48ab10

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal Kronecker InnerProductSpace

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


end ExB

namespace L3
open ExB

lemma isKraus_comp {α β γ ι κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [Fintype ι] [Fintype κ]
    {f : SupOp α β} {g : SupOp β γ} {K : ι → Matrix β α ℂ} {L : κ → Matrix γ β ℂ}
    (hf : IsKraus f K) (hg : IsKraus g L) :
    IsKraus (fun X => g (f X)) (fun p : κ × ι => L p.1 * K p.2) := by
  refine ⟨?_, ?_⟩
  · intro X
    simp only [hg.1, hf.1, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, (K i)ᴴ * (L j)ᴴ * (L j * K i) = (K i)ᴴ * K i := by
      intro i
      rw [show ∑ j, (K i)ᴴ * (L j)ᴴ * (L j * K i) = (K i)ᴴ * (∑ j, (L j)ᴴ * L j) * K i by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]]
      rw [hg.2, Matrix.mul_one]
    simp only [this]
    exact hf.2

lemma isKraus_submatrix {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) :
    IsKraus (fun X : Matrix α α ℂ => X.submatrix e e)
      (fun _ : Unit => (Matrix.of fun (y : β) (x : α) => if x = e y then (1 : ℂ) else 0)) := by
  refine ⟨?_, ?_⟩
  · intro X
    ext y y'
    simp only [Fintype.univ_unit, Finset.sum_singleton, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.conjTranspose_apply]
    simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · ext x x'
    simp only [Fintype.univ_unit, Finset.sum_singleton, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm x)]
    · by_cases h : x = x'
      · subst h; simp
      · simp [h, eq_comm]
    · intro y _ hy
      have : x ≠ e y := fun h => hy (by rw [h]; simp)
      simp [this]
    · simp

lemma isKraus_kron {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (φv : γ → ℂ) (hφ : star φv ⬝ᵥ φv = 1) :
    IsKraus (fun X : Matrix α α ℂ => Matrix.kroneckerMap (· * ·) X (ketBra φv φv))
      (fun _ : Unit => (Matrix.of fun (p : α × γ) (x : α) => if p.1 = x then φv p.2 else 0)) := by
  refine ⟨?_, ?_⟩
  · intro X
    ext p p'
    simp only [Fintype.univ_unit, Finset.sum_singleton, Matrix.kroneckerMap_apply, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single p'.1 (fun x' _ hx' => by rw [if_neg (Ne.symm hx'), star_zero, mul_zero])
      (by simp)]
    rw [if_pos rfl, Finset.sum_eq_single p.1 (fun x _ hx => by rw [if_neg (Ne.symm hx), zero_mul])
      (by simp), if_pos rfl]
    ring
  · ext x x'
    simp only [Fintype.univ_unit, Finset.sum_singleton, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun c _ => by
      rw [if_neg hy, star_zero, zero_mul]) (by simp)]
    simp only [if_true]
    by_cases h : x = x'
    · subst h
      simp only [if_true]
      have := hφ
      simp only [dotProduct, Pi.star_apply] at this
      exact this
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

lemma isKraus_ptr {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] :
    IsKraus (fun X : Matrix (α × γ) (α × γ) ℂ => WildeQIT.partialTraceRight X)
      (fun g : γ => (Matrix.of fun (x : α) (p : α × γ) => if p = (x, g) then (1 : ℂ) else 0)) := by
  refine ⟨?_, ?_⟩
  · intro X
    ext x x'
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · ext p p'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single p.2]
    · rw [Finset.sum_eq_single p.1]
      · simp only [Prod.mk.eta, if_true, star_one, one_mul]
        by_cases h : p' = p
        · simp [h]
        · rw [if_neg h, if_neg (Ne.symm h)]
      · intro x _ hx
        rw [if_neg (fun h => hx (congrArg Prod.fst h).symm)]
        simp
      · simp
    · intro g _ hg
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg (fun h => hg (congrArg Prod.snd h).symm)]
      simp
    · simp

variable {a b q : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype q] [DecidableEq q]

lemma tensorPow_ketBra (s : ℕ) (φ : a → ℂ) :
    tensorPow s (ketBra φ φ) = ketBra (fun xp : Fin s → a => ∏ j, φ (xp j))
      (fun xp : Fin s → a => ∏ j, φ (xp j)) := by
  ext x y
  simp only [tensorPow, piTensor, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_prod, ← Finset.prod_mul_distrib]

lemma unit_prod (s : ℕ) (φ : a → ℂ) (hφ : IsUnitVec φ) :
    star (fun xp : Fin s → a => ∏ j, φ (xp j)) ⬝ᵥ (fun xp : Fin s → a => ∏ j, φ (xp j)) = 1 := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin s) (x : a) => star (φ x) * φ x)]
  have : ∑ x, star (φ x) * φ x = 1 := by
    have := hφ
    simp only [IsUnitVec, dotProduct, Pi.star_apply] at this
    exact this
  simp only [this, Finset.prod_const_one]

lemma isKraus_block {n m k s : ℕ} (h : n = m * k + s) {E : SupOp q (Fin k → a)}
    {D : SupOp (Fin k → b) q} {N : SupOp (Fin n → a) (Fin n → b)} {ιE ιD ιN : Type}
    [Fintype ιE] [Fintype ιD] [Fintype ιN] {KE : ιE → Matrix (Fin k → a) q ℂ}
    {KD : ιD → Matrix q (Fin k → b) ℂ} {KN : ιN → Matrix (Fin n → b) (Fin n → a) ℂ}
    (hE : IsKraus E KE) (hD : IsKraus D KD) (hN : IsKraus N KN) (φ : a → ℂ) (hφ : IsUnitVec φ) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix (Fin m → q) (Fin m → q) ℂ),
      IsKraus (blockChannel h E D N φ) K := by
  classical
  have h1 := isKraus_tensorPowMap hE m
  have h2 := isKraus_kron (α := Fin m → Fin k → a) (fun xp : Fin s → a => ∏ j, φ (xp j))
    (unit_prod s φ hφ)
  have h3 := isKraus_submatrix (blockEquiv h a)
  have h5 := isKraus_submatrix (blockEquiv h b).symm
  have h6 := isKraus_ptr (α := Fin m → Fin k → b) (γ := Fin s → b)
  have h7 := isKraus_tensorPowMap hD m
  have c7 := isKraus_comp (isKraus_comp (isKraus_comp (isKraus_comp (isKraus_comp
    (isKraus_comp h1 h2) h3) hN) h5) h6) h7
  have hfun : blockChannel h E D N φ = fun X => tensorPowMap D m (WildeQIT.partialTraceRight
      ((N ((Matrix.kroneckerMap (· * ·) (tensorPowMap E m X)
        (ketBra (fun xp : Fin s → a => ∏ j, φ (xp j)) (fun xp : Fin s → a => ∏ j, φ (xp j)))).submatrix
          (blockEquiv h a) (blockEquiv h a))).submatrix (blockEquiv h b).symm
        (blockEquiv h b).symm)) := by
    funext X
    simp only [blockChannel, tensorPow_ketBra]
  rw [hfun]
  exact ⟨_, inferInstance, _, c7⟩

/-- The site index map behind `blockEquiv`. -/
def bidx {n m k s : ℕ} (h : n = m * k + s) : Fin n ≃ (Fin m × Fin k) ⊕ Fin s :=
  (finCongr h).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

lemma blockEquiv_fst {n m k s : ℕ} (h : n = m * k + s) {T : Type} (u : Fin n → T) (i : Fin m)
    (j : Fin k) : (blockEquiv h T u).1 i j = u ((bidx h).symm (Sum.inl (i, j))) := rfl

lemma blockEquiv_snd {n m k s : ℕ} (h : n = m * k + s) {T : Type} (u : Fin n → T) (j : Fin s) :
    (blockEquiv h T u).2 j = u ((bidx h).symm (Sum.inr j)) := rfl

/-- The site permutation moving whole blocks by `σ`. -/
def piB {n m k s : ℕ} (h : n = m * k + s) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  ((bidx h).trans (Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl _)) (Equiv.refl _))).trans
    (bidx h).symm

lemma piB_symm_inl {n m k s : ℕ} (h : n = m * k + s) (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (j : Fin k) : (piB h σ).symm ((bidx h).symm (Sum.inl (i, j))) =
      (bidx h).symm (Sum.inl (σ.symm i, j)) := by
  simp [piB]

lemma piB_symm_inr {n m k s : ℕ} (h : n = m * k + s) (σ : Equiv.Perm (Fin m)) (j : Fin s) :
    (piB h σ).symm ((bidx h).symm (Sum.inr j)) = (bidx h).symm (Sum.inr j) := by
  simp [piB]

section Ext

variable {n m k s : ℕ} (h : n = m * k + s)
variable {E0 ιE ιD : Type} [Fintype E0] [DecidableEq E0] [Fintype ιE] [DecidableEq ιE]
  [Fintype ιD] [DecidableEq ιD]
variable (KE : ιE → Matrix (Fin k → a) q ℂ) (KD : ιD → Matrix q (Fin k → b) ℂ) (φ : a → ℂ)

/-- Normalizations. -/
noncomputable def c0 (a q : Type) [Fintype a] [Fintype q] (k : ℕ) : ℂ :=
  ((Real.sqrt ((Fintype.card a : ℝ) ^ k / Fintype.card q) : ℝ) : ℂ)

noncomputable def c1 (a : Type) [Fintype a] : ℂ := ((Real.sqrt (Fintype.card a : ℝ) : ℝ) : ℂ)

/-- The block operator `ℒ((BA'E₀)^k) → Q Q' E'`. -/
noncomputable def Wb (z : (q × q) × (ιD × (Fin k → E0) × ιE)) (U : Fin k → (b × a) × E0) : ℂ :=
  c0 a q k * KD z.2.1 z.1.1 (fun j => (U j).1.1) * KE z.2.2.2 (fun j => (U j).1.2) z.1.2 *
    (if (fun j => (U j).2) = z.2.2.1 then 1 else 0)

/-- The padding functional. -/
noncomputable def padf (p : b × E0) (u : (b × a) × E0) : ℂ :=
  c1 a * (if u.1.1 = p.1 then 1 else 0) * φ u.1.2 * (if u.2 = p.2 then 1 else 0)

/-- The operators producing the extension of the block channel. -/
noncomputable def Gp (p : Fin s → b × E0) :
    Matrix (Fin m → (q × q) × (ιD × (Fin k → E0) × ιE)) (Fin n → (b × a) × E0) ℂ :=
  Matrix.of fun Z u => (∏ i, Wb KE KD (Z i) ((blockEquiv h _ u).1 i)) *
    ∏ j, padf φ (p j) ((blockEquiv h _ u).2 j)

lemma Gp_perm (σ : Equiv.Perm (Fin m)) (p : Fin s → b × E0) :
    permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ * Gp h KE KD φ p =
      Gp h KE KD φ p * permMat (c := (b × a) × E0) (piB h σ) := by
  ext Z u
  have hL : (permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ * Gp h KE KD φ p) Z u =
      Gp h KE KD φ p (Z ∘ σ) u := by
    simp [permMat, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq']
  have hR : (Gp h KE KD φ p * permMat (c := (b × a) × E0) (piB h σ)) Z u =
      Gp h KE KD φ p Z (u ∘ (piB h σ).symm) := by
    simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (u ∘ (piB h σ).symm)]
    · rw [if_pos]
      funext t
      simp
    · intro u' _ hu'
      rw [if_neg]
      intro h'
      apply hu'
      rw [h']
      funext t
      simp
    · simp
  rw [hL, hR]
  simp only [Gp, Matrix.of_apply]
  congr 1
  · rw [← Equiv.prod_comp σ (fun i => Wb KE KD (Z i) ((blockEquiv h _ (u ∘ (piB h σ).symm)).1 i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    funext j
    rw [blockEquiv_fst, blockEquiv_fst]
    simp only [Function.comp_apply]
    rw [piB_symm_inl]
    simp
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [blockEquiv_snd, blockEquiv_snd]
    simp only [Function.comp_apply]
    rw [piB_symm_inr]

/-- The purification of the block reference channel. -/
noncomputable def thetaB (θ0 : (b × a) × E0 → ℂ) (z : (q × q) × (ιD × (Fin k → E0) × ιE)) : ℂ :=
  ∑ U : Fin k → (b × a) × E0, Wb KE KD z U * ∏ j, θ0 (U j)

lemma thetaB_eq (θ0 : (b × a) × E0 → ℂ) (zQ zQ' : q) (β : ιD) (e : Fin k → E0) (α : ιE) :
    thetaB KE KD θ0 ((zQ, zQ'), (β, e, α)) = c0 a q k * ∑ y : Fin k → b, ∑ x : Fin k → a,
      KD β zQ y * KE α x zQ' * ∏ j, θ0 ((y j, x j), e j) := by
  classical
  simp only [thetaB, Wb]
  rw [sum_pairs]
  rw [Finset.sum_congr rfl (fun yx _ => by
    rw [Finset.sum_eq_single e (fun e'' _ he'' => by
      simp only [show (fun j => ((fun i => (yx i, e'' i)) j).2) = e'' from rfl, if_neg he'',
        mul_zero, zero_mul]) (by simp)])]
  rw [sum_pairs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [if_true]
  ring

lemma c0_sq : c0 a q k * star (c0 a q k) = (Fintype.card a : ℂ) ^ k / Fintype.card q := by
  simp only [c0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

lemma c1_sq : c1 a * star (c1 a) = (Fintype.card a : ℂ) := by
  simp only [c1, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

lemma sum_env_prod (θ0 : (b × a) × E0 → ℂ) (Φ : SupOp a b)
    (hθ0 : ∀ p p', ∑ e, θ0 (p, e) * star (θ0 (p', e)) = choi Φ p p')
    (y y' : Fin k → b) (x x' : Fin k → a) :
    ∑ e : Fin k → E0, (∏ j, θ0 ((y j, x j), e j)) * star (∏ j, θ0 ((y' j, x' j), e j)) =
      ∏ j, choi Φ (y j, x j) (y' j, x' j) := by
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j e => θ0 ((y j, x j), e) * star (θ0 ((y' j, x' j), e)))]
  exact Finset.prod_congr rfl fun j _ => hθ0 _ _

lemma conj_entry {α β : Type} [Fintype α] [Fintype β] (K : Matrix β α ℂ) (Z : Matrix α α ℂ)
    (i j : β) : (K * Z * Kᴴ) i j = ∑ y, ∑ y', K i y * Z y y' * star (K j y') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma bilin {Y X Ee : Type} [Fintype Y] [Fintype X] [Fintype Ee] (A A' : Y → X → ℂ)
    (g g' : Y → X → Ee → ℂ) :
    ∑ e, (∑ y, ∑ x, A y x * g y x e) * star (∑ y, ∑ x, A' y x * g' y x e) =
      ∑ y, ∑ x, ∑ y', ∑ x', A y x * star (A' y' x') * ∑ e, g y x e * star (g' y' x' e) := by
  have hexp : ∀ e, (∑ y, ∑ x, A y x * g y x e) * star (∑ y', ∑ x', A' y' x' * g' y' x' e) =
      ∑ y, ∑ x, ∑ y', ∑ x', (A y x * g y x e) * (star (A' y' x') * star (g' y' x' e)) := by
    intro e
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [star_mul']
  rw [Finset.sum_congr rfl (fun e _ => hexp e)]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma reorder5 {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (g : A → B → C → D → F → ℂ) :
    ∑ y, ∑ y', ∑ x, ∑ x', ∑ α, g y y' x x' α = ∑ α, ∑ y, ∑ x, ∑ y', ∑ x', g y y' x x' α := by
  calc ∑ y, ∑ y', ∑ x, ∑ x', ∑ α, g y y' x x' α
      = ∑ y, ∑ y', ∑ x, ∑ α, ∑ x', g y y' x x' α :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ α, ∑ x, ∑ x', g y y' x x' α :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => Finset.sum_comm
    _ = ∑ y, ∑ α, ∑ y', ∑ x, ∑ x', g y y' x x' α :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ α, ∑ y, ∑ y', ∑ x, ∑ x', g y y' x x' α := Finset.sum_comm
    _ = ∑ α, ∑ y, ∑ x, ∑ y', ∑ x', g y y' x x' α :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma ptr_thetaB (ha : (Fintype.card a : ℂ) ≠ 0) (Φ : SupOp a b) (E : SupOp q (Fin k → a))
    (D : SupOp (Fin k → b) q) (hE : IsKraus E KE) (hD : IsKraus D KD) (θ0 : (b × a) × E0 → ℂ)
    (hθ0 : ∀ p p', ∑ e, θ0 (p, e) * star (θ0 (p', e)) = choi Φ p p') :
    WildeQIT.partialTraceRight (ketBra (thetaB KE KD θ0) (thetaB KE KD θ0)) =
      choi (fun X => D (tensorPowMap Φ k (E X))) := by
  classical
  ext ⟨zQ, zQ'⟩ ⟨wQ, wQ'⟩
  set T : ιD → ιE → (Fin k → b) → (Fin k → a) → (Fin k → b) → (Fin k → a) → ℂ :=
    fun β α y x y' x' => KD β zQ y * KE α x zQ' * (star (KD β wQ y') * star (KE α x' wQ')) *
      ∏ j, Φ (Matrix.single (x j) (x' j) 1) (y j) (y' j) with hT
  have hL : WildeQIT.partialTraceRight (ketBra (thetaB KE KD θ0) (thetaB KE KD θ0)) (zQ, zQ')
      (wQ, wQ') = (c0 a q k * star (c0 a q k) * ((Fintype.card a : ℂ)⁻¹) ^ k) *
        ∑ β, ∑ α, ∑ y, ∑ x, ∑ y', ∑ x', T β α y x y' x' := by
    simp only [WildeQIT.partialTraceRight, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [thetaB_eq]
    have h1 : ∀ e : Fin k → E0, (c0 a q k * ∑ y : Fin k → b, ∑ x : Fin k → a,
        KD β zQ y * KE α x zQ' * ∏ j, θ0 ((y j, x j), e j)) *
        star (c0 a q k * ∑ y : Fin k → b, ∑ x : Fin k → a,
        KD β wQ y * KE α x wQ' * ∏ j, θ0 ((y j, x j), e j)) =
        (c0 a q k * star (c0 a q k)) * ((∑ y : Fin k → b, ∑ x : Fin k → a,
        KD β zQ y * KE α x zQ' * ∏ j, θ0 ((y j, x j), e j)) *
        star (∑ y : Fin k → b, ∑ x : Fin k → a,
        KD β wQ y * KE α x wQ' * ∏ j, θ0 ((y j, x j), e j))) := by
      intro e; rw [star_mul']; ring
    simp only [h1]
    rw [← Finset.mul_sum]
    have hb := bilin (fun y x => KD β zQ y * KE α x zQ')
      (fun y x => KD β wQ y * KE α x wQ') (fun y x (e : Fin k → E0) => ∏ j, θ0 ((y j, x j), e j))
      (fun y x (e : Fin k → E0) => ∏ j, θ0 ((y j, x j), e j))
    rw [hb]
    simp only [sum_env_prod θ0 Φ hθ0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
    have h2 : ∏ j, choi Φ (y j, x j) (y' j, x' j) = ((Fintype.card a : ℂ)⁻¹) ^ k *
        ∏ j, Φ (Matrix.single (x j) (x' j) 1) (y j) (y' j) := by
      simp only [choi, Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [h2, hT]
    simp only [star_mul']
    ring
  have hR : choi (fun X => D (tensorPowMap Φ k (E X))) (zQ, zQ') (wQ, wQ') =
      (Fintype.card q : ℂ)⁻¹ * ∑ β, ∑ α, ∑ y, ∑ x, ∑ y', ∑ x', T β α y x y' x' := by
    simp only [choi, Matrix.of_apply]
    congr 1
    rw [hD.1, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [conj_entry]
    have h3 : ∀ y y' : Fin k → b, tensorPowMap Φ k (E (Matrix.single zQ' wQ' 1)) y y' =
        ∑ x, ∑ x', ∑ α, KE α x zQ' * star (KE α x' wQ') *
          ∏ j, Φ (Matrix.single (x j) (x' j) 1) (y j) (y' j) := by
      intro y y'
      simp only [tensorPowMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, piTensor,
        Matrix.of_apply, hE.1, mul_single_mul_apply', Finset.sum_mul]
    simp only [h3, Finset.mul_sum, Finset.sum_mul]
    rw [reorder5]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' _ =>
        Finset.sum_congr rfl fun x' _ => ?_
    rw [hT]
    ring
  rw [hL, hR, c0_sq]
  congr 1
  rw [inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero k ha), one_div]

/-- The system part of `Gp`. -/
noncomputable def gsys (Zs : Fin m → q × q) (β : Fin m → ιD) (α : Fin m → ιE) (wp : Fin s → b)
    (us : Fin n → b × a) : ℂ :=
  (∏ i, c0 a q k * KD (β i) (Zs i).1 (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).1) *
      KE (α i) (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).2) (Zs i).2) *
    ∏ j, (c1 a * (if (us ((bidx h).symm (Sum.inr j))).1 = wp j then 1 else 0) *
      φ (us ((bidx h).symm (Sum.inr j))).2)

lemma Gp_factor (p : Fin s → b × E0) (Zs : Fin m → q × q)
    (e' : Fin m → ιD × (Fin k → E0) × ιE) (u : Fin n → (b × a) × E0) :
    Gp h KE KD φ p (fun i => (Zs i, e' i)) u =
      gsys h KE KD φ Zs (fun i => (e' i).1) (fun i => (e' i).2.2) (fun j => (p j).1)
          (fun t => (u t).1) *
        (if (fun t => (u t).2) = (blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2))
          then 1 else 0) := by
  have hind : (if (fun t => (u t).2) = (blockEquiv h E0).symm ((fun i => (e' i).2.1),
      (fun j => (p j).2)) then (1 : ℂ) else 0) =
      (∏ i, (if (fun j => (u ((bidx h).symm (Sum.inl (i, j)))).2) = (e' i).2.1 then (1 : ℂ) else 0)) *
        ∏ j, (if (u ((bidx h).symm (Sum.inr j))).2 = (p j).2 then (1 : ℂ) else 0) := by
    have hiff : (fun t => (u t).2) = (blockEquiv h E0).symm ((fun i => (e' i).2.1),
        (fun j => (p j).2)) ↔
        (∀ i, (fun j => (u ((bidx h).symm (Sum.inl (i, j)))).2) = (e' i).2.1) ∧
          ∀ j, (u ((bidx h).symm (Sum.inr j))).2 = (p j).2 := by
      rw [Equiv.eq_symm_apply, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => congrFun h1 i, fun j => congrFun h2 j⟩
      · rintro ⟨h1, h2⟩
        exact ⟨funext fun i => h1 i, funext fun j => h2 j⟩
    by_cases hc : (fun t => (u t).2) = (blockEquiv h E0).symm ((fun i => (e' i).2.1),
        (fun j => (p j).2))
    · rw [if_pos hc]
      obtain ⟨h1, h2⟩ := hiff.mp hc
      rw [Finset.prod_eq_one (fun i _ => if_pos (h1 i)), Finset.prod_eq_one (fun j _ => if_pos (h2 j)),
        one_mul]
    · rw [if_neg hc]
      by_cases h1 : ∀ i, (fun j => (u ((bidx h).symm (Sum.inl (i, j)))).2) = (e' i).2.1
      · have h2 : ¬ ∀ j, (u ((bidx h).symm (Sum.inr j))).2 = (p j).2 := fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
        push Not at h2
        obtain ⟨j, hj⟩ := h2
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
      · push Not at h1
        obtain ⟨i, hi⟩ := h1
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  rw [hind]
  simp only [Gp, gsys, Wb, padf, Matrix.of_apply, blockEquiv_fst, blockEquiv_snd]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

lemma reorder_eb {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    [Fintype G] (g : A → B → C → D → F → G → ℂ) :
    ∑ eb, ∑ α, ∑ wp, ∑ ep, ∑ us, ∑ us', g eb α wp ep us us' =
      ∑ α, ∑ wp, ∑ us, ∑ us', ∑ eb, ∑ ep, g eb α wp ep us us' := by
  calc ∑ eb, ∑ α, ∑ wp, ∑ ep, ∑ us, ∑ us', g eb α wp ep us us'
      = ∑ α, ∑ eb, ∑ wp, ∑ ep, ∑ us, ∑ us', g eb α wp ep us us' := Finset.sum_comm
    _ = ∑ α, ∑ wp, ∑ eb, ∑ ep, ∑ us, ∑ us', g eb α wp ep us us' :=
        Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ α, ∑ wp, ∑ eb, ∑ us, ∑ ep, ∑ us', g eb α wp ep us us' :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun wp _ =>
          Finset.sum_congr rfl fun eb _ => Finset.sum_comm
    _ = ∑ α, ∑ wp, ∑ us, ∑ eb, ∑ ep, ∑ us', g eb α wp ep us us' :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun wp _ => Finset.sum_comm
    _ = ∑ α, ∑ wp, ∑ us, ∑ eb, ∑ us', ∑ ep, g eb α wp ep us us' :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun wp _ =>
          Finset.sum_congr rfl fun us _ => Finset.sum_congr rfl fun eb _ => Finset.sum_comm
    _ = ∑ α, ∑ wp, ∑ us, ∑ us', ∑ eb, ∑ ep, g eb α wp ep us us' :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun wp _ =>
          Finset.sum_congr rfl fun us _ => Finset.sum_comm

/-- The extension of the block channel's Choi state. -/
noncomputable def rhoExt (ρ0 : Matrix (Fin n → (b × a) × E0) (Fin n → (b × a) × E0) ℂ) :
    Matrix (Fin m → (q × q) × (ιD × (Fin k → E0) × ιE))
      (Fin m → (q × q) × (ιD × (Fin k → E0) × ιE)) ℂ :=
  ∑ p : Fin s → b × E0, Gp h KE KD φ p * ρ0 * (Gp h KE KD φ p)ᴴ

lemma trEn_ext (ρ0 : Matrix (Fin n → (b × a) × E0) (Fin n → (b × a) × E0) ℂ)
    (Zs Ws : Fin m → q × q) :
    trEn (rhoExt h KE KD φ ρ0) Zs Ws =
      ∑ β : Fin m → ιD, ∑ α : Fin m → ιE, ∑ wp : Fin s → b, ∑ us : Fin n → b × a,
        ∑ us' : Fin n → b × a,
        gsys h KE KD φ Zs β α wp us * trEn ρ0 us us' * star (gsys h KE KD φ Ws β α wp us') := by
  have h1 : trEn (rhoExt h KE KD φ ρ0) Zs Ws =
      ∑ e' : Fin m → ιD × (Fin k → E0) × ιE, ∑ p : Fin s → b × E0, ∑ us : Fin n → b × a,
        ∑ us' : Fin n → b × a,
        gsys h KE KD φ Zs (fun i => (e' i).1) (fun i => (e' i).2.2) (fun j => (p j).1) us *
          ρ0 (fun t => (us t, (blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2)) t))
            (fun t => (us' t, (blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2)) t)) *
          star (gsys h KE KD φ Ws (fun i => (e' i).1) (fun i => (e' i).2.2) (fun j => (p j).1) us') := by
    simp only [rhoExt, trEn, Matrix.of_apply, Matrix.sum_apply, conj_entry, Gp_factor]
    refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun p _ => ?_
    rw [sum_pairs]
    refine Finset.sum_congr rfl fun us _ => ?_
    rw [Finset.sum_eq_single ((blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2)))]
    · rw [sum_pairs]
      refine Finset.sum_congr rfl fun us' _ => ?_
      rw [Finset.sum_eq_single ((blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2)))]
      · simp only [if_true, mul_one, star_mul', star_one]
      · intro ue' _ hue'
        have : (fun t => ((fun i => (us' i, ue' i)) t).2) ≠
            (blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2)) := by
          simpa using hue'
        rw [if_neg this, mul_zero, star_zero, mul_zero]
      · simp
    · intro ue _ hue
      have : (fun t => ((fun i => (us i, ue i)) t).2) ≠
          (blockEquiv h E0).symm ((fun i => (e' i).2.1), (fun j => (p j).2)) := by
        simpa using hue
      refine Finset.sum_eq_zero fun u' _ => ?_
      rw [if_neg this, mul_zero, zero_mul, zero_mul]
    · simp
  rw [h1, sum_pairs]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_pairs]
  simp only [sum_pairs (fun p : Fin s → b × E0 => _)]
  rw [reorder_eb]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun wp _ =>
    Finset.sum_congr rfl fun us _ => Finset.sum_congr rfl fun us' _ => ?_
  simp only [trEn, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (blockEquiv h E0).symm (fun ue => gsys h KE KD φ Zs β α wp us *
    ρ0 (fun t => (us t, ue t)) (fun t => (us' t, ue t)) * star (gsys h KE KD φ Ws β α wp us')))

lemma kraus_linear {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    f X = ∑ x, ∑ x', X x x' • f (Matrix.single x x' 1) := by
  simp only [hK.1, Finset.smul_sum]
  simp only [conj_eq_sum_single _ X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm

lemma tensorPowMap_apply' {α β : Type} [Fintype α] [DecidableEq α] (f : SupOp α β) (r : ℕ)
    (X : Matrix (Fin r → α) (Fin r → α) ℂ) (y y' : Fin r → β) :
    tensorPowMap f r X y y' = ∑ x, ∑ x', X x x' * ∏ i, f (Matrix.single (x i) (x' i) 1) (y i) (y' i) := by
  simp only [tensorPowMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, piTensor,
    Matrix.of_apply]

lemma choiSites_block {ιN : Type} [Fintype ιN] (E : SupOp q (Fin k → a)) (D : SupOp (Fin k → b) q)
    (N : SupOp (Fin n → a) (Fin n → b)) (KN : ιN → Matrix (Fin n → b) (Fin n → a) ℂ)
    (hE : IsKraus E KE) (hD : IsKraus D KD) (hN : IsKraus N KN) (Zs Ws : Fin m → q × q) :
    choiSites (blockChannel h E D N φ) Zs Ws = ((Fintype.card q : ℂ) ^ m)⁻¹ *
      ∑ y : Fin m → Fin k → b, ∑ y' : Fin m → Fin k → b, ∑ wp : Fin s → b, ∑ u : Fin n → a,
        ∑ u' : Fin n → a,
        (∏ i, ∑ β, KD β (Zs i).1 (y i) * star (KD β (Ws i).1 (y' i))) *
        (∏ i, ∑ α, KE α (fun j => u ((bidx h).symm (Sum.inl (i, j)))) (Zs i).2 *
          star (KE α (fun j => u' ((bidx h).symm (Sum.inl (i, j)))) (Ws i).2)) *
        (∏ j, φ (u ((bidx h).symm (Sum.inr j))) * star (φ (u' ((bidx h).symm (Sum.inr j))))) *
        N (Matrix.single u u' 1) ((blockEquiv h b).symm (y, wp)) ((blockEquiv h b).symm (y', wp)) := by
  simp only [choiSites, Matrix.of_apply, blockChannel]
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  congr 1
  rw [tensorPowMap_apply']
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun wp _ => ?_
  rw [kraus_linear hN]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorPowMap_single', piTensor,
    Matrix.of_apply, tensorPow, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, hE.1, hD.1,
    Matrix.sum_apply, mul_single_mul_apply']
  rw [show ((blockEquiv h a) u).1 = fun i j => u ((bidx h).symm (Sum.inl (i, j))) from rfl,
    show ((blockEquiv h a) u').1 = fun i j => u' ((bidx h).symm (Sum.inl (i, j))) from rfl,
    show ((blockEquiv h a) u).2 = fun j => u ((bidx h).symm (Sum.inr j)) from rfl,
    show ((blockEquiv h a) u').2 = fun j => u' ((bidx h).symm (Sum.inr j)) from rfl]
  ring

lemma sum_sum_mul4 {I J : Type} [Fintype I] [Fintype J] (A R : ℂ) (P : I → ℂ) (Q : J → ℂ) :
    ∑ i, ∑ j, A * P i * Q j * R = A * (∑ i, P i) * (∑ j, Q j) * R := by
  calc ∑ i, ∑ j, A * P i * Q j * R = ∑ i, (A * P i) * ((∑ j, Q j) * R) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = A * (∑ i, P i) * (∑ j, Q j) * R := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

lemma star_ite01 (P : Prop) [Decidable P] : star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp

lemma gsys_sum (Zs Ws : Fin m → q × q) (wp : Fin s → b) (us us' : Fin n → b × a) (X : ℂ) :
    ∑ β : Fin m → ιD, ∑ α : Fin m → ιE,
      gsys h KE KD φ Zs β α wp us * X * star (gsys h KE KD φ Ws β α wp us') =
    X * ((c0 a q k * star (c0 a q k)) ^ m * (c1 a * star (c1 a)) ^ s) *
      (∏ i, ∑ β, KD β (Zs i).1 (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).1) *
        star (KD β (Ws i).1 (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).1))) *
      (∏ i, ∑ α, KE α (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).2) (Zs i).2 *
        star (KE α (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).2) (Ws i).2)) *
      (∏ j, (if (us ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
        (if (us' ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
        φ (us ((bidx h).symm (Sum.inr j))).2 * star (φ (us' ((bidx h).symm (Sum.inr j))).2)) := by
  have hsplit : ∀ (β : Fin m → ιD) (α : Fin m → ιE),
      gsys h KE KD φ Zs β α wp us * X * star (gsys h KE KD φ Ws β α wp us') =
      X * ((c0 a q k * star (c0 a q k)) ^ m * (c1 a * star (c1 a)) ^ s) *
        (∏ i, KD (β i) (Zs i).1 (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).1) *
          star (KD (β i) (Ws i).1 (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).1))) *
        (∏ i, KE (α i) (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).2) (Zs i).2 *
          star (KE (α i) (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).2) (Ws i).2)) *
        (∏ j, (if (us ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
          (if (us' ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
          φ (us ((bidx h).symm (Sum.inr j))).2 * star (φ (us' ((bidx h).symm (Sum.inr j))).2)) := by
    intro β α
    simp only [gsys, star_mul', star_prod, star_ite01, star_pow, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp only [hsplit]
  rw [sum_sum_mul4]
  rw [← Fintype.prod_sum (fun i β => KD β (Zs i).1 (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).1) *
        star (KD β (Ws i).1 (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).1)))]
  rw [← Fintype.prod_sum (fun i α => KE α (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).2) (Zs i).2 *
        star (KE α (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).2) (Ws i).2))]

lemma prod_ite_eq_fun3 {r : ℕ} {α : Type} [DecidableEq α] (f g : Fin r → α) :
    ∏ i, (if f i = g i then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases hfg : f = g
  · subst hfg; simp
  · rw [if_neg hfg]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc; push Not at hc; exact hfg (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma sum_block_collapse (wp : Fin s → b) (H : (Fin n → b) → ℂ) :
    ∑ uB : Fin n → b, (if (blockEquiv h b uB).2 = wp then (1 : ℂ) else 0) * H uB =
      ∑ y : Fin m → Fin k → b, H ((blockEquiv h b).symm (y, wp)) := by
  rw [← Equiv.sum_comp (blockEquiv h b).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single wp (fun wp' _ hwp' => by rw [if_neg hwp', zero_mul]) (by simp)]
  rw [if_pos rfl, one_mul]

lemma reorder_ba {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (g : A → B → C → D → F → ℂ) :
    ∑ β, ∑ α, ∑ wp, ∑ us, ∑ us', g β α wp us us' = ∑ wp, ∑ us, ∑ us', ∑ β, ∑ α, g β α wp us us' := by
  calc ∑ β, ∑ α, ∑ wp, ∑ us, ∑ us', g β α wp us us'
      = ∑ β, ∑ wp, ∑ us, ∑ us', ∑ α, g β α wp us us' := by
        refine Finset.sum_congr rfl fun β _ => ?_
        calc ∑ α, ∑ wp, ∑ us, ∑ us', g β α wp us us' = ∑ wp, ∑ α, ∑ us, ∑ us', g β α wp us us' :=
              Finset.sum_comm
          _ = ∑ wp, ∑ us, ∑ α, ∑ us', g β α wp us us' :=
              Finset.sum_congr rfl fun wp _ => Finset.sum_comm
          _ = ∑ wp, ∑ us, ∑ us', ∑ α, g β α wp us us' :=
              Finset.sum_congr rfl fun wp _ => Finset.sum_congr rfl fun us _ => Finset.sum_comm
    _ = ∑ wp, ∑ us, ∑ us', ∑ β, ∑ α, g β α wp us us' := by
        calc ∑ β, ∑ wp, ∑ us, ∑ us', ∑ α, g β α wp us us'
            = ∑ wp, ∑ β, ∑ us, ∑ us', ∑ α, g β α wp us us' := Finset.sum_comm
          _ = ∑ wp, ∑ us, ∑ β, ∑ us', ∑ α, g β α wp us us' :=
              Finset.sum_congr rfl fun wp _ => Finset.sum_comm
          _ = ∑ wp, ∑ us, ∑ us', ∑ β, ∑ α, g β α wp us us' :=
              Finset.sum_congr rfl fun wp _ => Finset.sum_congr rfl fun us _ => Finset.sum_comm

lemma reorder_w {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (g : A → B → C → D → F → ℂ) :
    ∑ wp, ∑ y, ∑ uA, ∑ y', ∑ uA', g wp y uA y' uA' =
      ∑ y, ∑ y', ∑ wp, ∑ uA, ∑ uA', g wp y uA y' uA' := by
  calc ∑ wp, ∑ y, ∑ uA, ∑ y', ∑ uA', g wp y uA y' uA'
      = ∑ y, ∑ wp, ∑ uA, ∑ y', ∑ uA', g wp y uA y' uA' := Finset.sum_comm
    _ = ∑ y, ∑ wp, ∑ y', ∑ uA, ∑ uA', g wp y uA y' uA' :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun wp _ => Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ wp, ∑ uA, ∑ uA', g wp y uA y' uA' :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma ext_trEn_eq {ιN : Type} [Fintype ιN] (ha : (Fintype.card a : ℂ) ≠ 0)
    (hq : (Fintype.card q : ℂ) ≠ 0)
    (E : SupOp q (Fin k → a)) (D : SupOp (Fin k → b) q)
    (N : SupOp (Fin n → a) (Fin n → b)) (KN : ιN → Matrix (Fin n → b) (Fin n → a) ℂ)
    (hE : IsKraus E KE) (hD : IsKraus D KD) (hN : IsKraus N KN)
    (ρ0 : Matrix (Fin n → (b × a) × E0) (Fin n → (b × a) × E0) ℂ) (hρ0tr : trEn ρ0 = choiSites N)
    (Zs Ws : Fin m → q × q) :
    trEn (rhoExt h KE KD φ ρ0) Zs Ws = choiSites (blockChannel h E D N φ) Zs Ws := by
  set Dq : (Fin m → Fin k → b) → (Fin m → Fin k → b) → ℂ := fun y y' =>
    ∏ i, ∑ β, KD β (Zs i).1 (y i) * star (KD β (Ws i).1 (y' i)) with hDq
  set Ea : (Fin n → a) → (Fin n → a) → ℂ := fun u u' =>
    ∏ i, ∑ α, KE α (fun j => u ((bidx h).symm (Sum.inl (i, j)))) (Zs i).2 *
      star (KE α (fun j => u' ((bidx h).symm (Sum.inl (i, j)))) (Ws i).2) with hEa
  set Ph : (Fin n → a) → (Fin n → a) → ℂ := fun u u' =>
    ∏ j, φ (u ((bidx h).symm (Sum.inr j))) * star (φ (u' ((bidx h).symm (Sum.inr j)))) with hPh
  set Cst : ℂ := (c0 a q k * star (c0 a q k)) ^ m * (c1 a * star (c1 a)) ^ s with hCst
  have hconst : ((Fintype.card (Fin n → a) : ℂ))⁻¹ * Cst = ((Fintype.card q : ℂ) ^ m)⁻¹ := by
    rw [hCst, c0_sq, c1_sq, Fintype.card_fun, Fintype.card_fin, h]
    push_cast
    rw [div_pow, ← pow_mul, pow_add, mul_comm k m]
    have hA1 : ((Fintype.card a : ℂ)) ^ (m * k) ≠ 0 := pow_ne_zero _ ha
    have hA2 : ((Fintype.card a : ℂ)) ^ s ≠ 0 := pow_ne_zero _ ha
    have hQ : ((Fintype.card q : ℂ)) ^ m ≠ 0 := pow_ne_zero _ hq
    field_simp
  set T : (Fin n → b) → (Fin n → b) → (Fin n → a) → (Fin n → a) → ℂ := fun uB uB' uA uA' =>
    ((Fintype.card (Fin n → a) : ℂ))⁻¹ * Cst * Dq (blockEquiv h b uB).1 (blockEquiv h b uB').1 *
      Ea uA uA' * Ph uA uA' * N (Matrix.single uA uA' 1) uB uB' with hT
  rw [trEn_ext, choiSites_block h KE KD φ E D N KN hE hD hN, hρ0tr, reorder_ba]
  simp only [gsys_sum]
  have hL1 : ∀ wp : Fin s → b, ∑ us : Fin n → b × a, ∑ us' : Fin n → b × a,
      choiSites N us us' * Cst *
      (∏ i, ∑ β, KD β (Zs i).1 (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).1) *
        star (KD β (Ws i).1 (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).1))) *
      (∏ i, ∑ α, KE α (fun j => (us ((bidx h).symm (Sum.inl (i, j)))).2) (Zs i).2 *
        star (KE α (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).2) (Ws i).2)) *
      (∏ j, (if (us ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
        (if (us' ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
        φ (us ((bidx h).symm (Sum.inr j))).2 * star (φ (us' ((bidx h).symm (Sum.inr j))).2)) =
      ∑ y : Fin m → Fin k → b, ∑ uA : Fin n → a, ∑ y' : Fin m → Fin k → b, ∑ uA' : Fin n → a,
        T ((blockEquiv h b).symm (y, wp)) ((blockEquiv h b).symm (y', wp)) uA uA' := by
    intro wp
    rw [sum_pairs]
    have e1 : ∀ (uB : Fin n → b) (uA : Fin n → a), ∑ us' : Fin n → b × a,
        choiSites N (fun i => (uB i, uA i)) us' * Cst *
        (∏ i, ∑ β, KD β (Zs i).1 (fun j => ((fun i => (uB i, uA i)) ((bidx h).symm (Sum.inl (i, j)))).1) *
          star (KD β (Ws i).1 (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).1))) *
        (∏ i, ∑ α, KE α (fun j => ((fun i => (uB i, uA i)) ((bidx h).symm (Sum.inl (i, j)))).2) (Zs i).2 *
          star (KE α (fun j => (us' ((bidx h).symm (Sum.inl (i, j)))).2) (Ws i).2)) *
        (∏ j, (if ((fun i => (uB i, uA i)) ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
          (if (us' ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
          φ ((fun i => (uB i, uA i)) ((bidx h).symm (Sum.inr j))).2 *
          star (φ (us' ((bidx h).symm (Sum.inr j))).2)) =
        (if (blockEquiv h b uB).2 = wp then (1 : ℂ) else 0) *
          ∑ uB' : Fin n → b, (if (blockEquiv h b uB').2 = wp then (1 : ℂ) else 0) *
            ∑ uA' : Fin n → a, T uB uB' uA uA' := by
      intro uB uA
      rw [sum_pairs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uB' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uA' _ => ?_
      have hp : (∏ j, (if ((fun i => (uB i, uA i)) ((bidx h).symm (Sum.inr j))).1 = wp j
          then (1 : ℂ) else 0) *
          (if ((fun i => (uB' i, uA' i)) ((bidx h).symm (Sum.inr j))).1 = wp j then (1 : ℂ) else 0) *
          φ ((fun i => (uB i, uA i)) ((bidx h).symm (Sum.inr j))).2 *
          star (φ ((fun i => (uB' i, uA' i)) ((bidx h).symm (Sum.inr j))).2)) =
          (if (blockEquiv h b uB).2 = wp then (1 : ℂ) else 0) *
          (if (blockEquiv h b uB').2 = wp then (1 : ℂ) else 0) * Ph uA uA' := by
        simp only [Finset.prod_mul_distrib, hPh]
        rw [prod_ite_eq_fun3 (fun j => uB ((bidx h).symm (Sum.inr j))) wp,
          prod_ite_eq_fun3 (fun j => uB' ((bidx h).symm (Sum.inr j))) wp, mul_assoc]
        rfl
      rw [hp]
      simp only [hT, choiSites, Matrix.of_apply, hDq, hEa]
      rw [show ((blockEquiv h b) uB).1 = fun i j => uB ((bidx h).symm (Sum.inl (i, j))) from rfl,
        show ((blockEquiv h b) uB').1 = fun i j => uB' ((bidx h).symm (Sum.inl (i, j))) from rfl]
      dsimp only
      ring
    simp only [e1]
    simp only [← Finset.mul_sum]
    rw [sum_block_collapse]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun uA _ => ?_
    rw [sum_block_collapse]
  refine Eq.trans (Finset.sum_congr rfl fun wp _ => hL1 wp) ?_
  rw [reorder_w]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun wp _ => Finset.sum_congr rfl fun uA _ =>
      Finset.sum_congr rfl fun uA' _ => ?_
  simp only [hT, Equiv.apply_symm_apply]
  rw [← hconst]
  simp only [hDq, hEa, hPh]
  ring

end Ext

section Basis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma vec_basis (θ : ι → ℂ) (hθ : IsUnitVec θ) (i0 : ι) :
    ∃ B : ι → ι → ℂ, B i0 = θ ∧ (∀ i i', ∑ x, star (B i x) * B i' x = if i = i' then 1 else 0) ∧
      (∀ x y, ∑ i, B i x * star (B i y) = if x = y then 1 else 0) := by
  classical
  have hon : Orthonormal ℂ (({i0} : Set ι).domRestrict (fun _ => (WithLp.toLp 2 θ : EuclideanSpace ℂ ι))) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    rw [if_pos hij]
    show ⟪(WithLp.toLp 2 θ : EuclideanSpace ℂ ι), WithLp.toLp 2 θ⟫_ℂ = 1
    rw [EuclideanSpace.inner_toLp_toLp]
    have := hθ
    simp only [IsUnitVec, dotProduct, Pi.star_apply] at this
    rw [← this, dotProduct]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ ι) (ι := ι) (by rw [finrank_euclideanSpace]) hon
  refine ⟨fun i x => (b i).ofLp x, ?_, ?_, ?_⟩
  · funext x
    show (b i0).ofLp x = θ x
    rw [hb i0 (Set.mem_singleton i0)]
  · intro i i'
    have := orthonormal_iff_ite.mp b.orthonormal i i'
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  · intro x y
    -- unitarity from the matrix with orthonormal columns being square
    let Bm : Matrix ι ι ℂ := Matrix.of fun x i => (b i).ofLp x
    have h1 : Bmᴴ * Bm = 1 := by
      ext i i'
      have := orthonormal_iff_ite.mp b.orthonormal i i'
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, Matrix.of_apply, Matrix.one_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
    have h2 : Bm * Bmᴴ = 1 := mul_eq_one_comm.mp h1
    have := congrFun (congrFun h2 x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, Matrix.of_apply,
      Matrix.one_apply] at this
    exact this


lemma prod_ite_eq_funB {n : ℕ} {α : Type} [DecidableEq α] (f g : Fin n → α) :
    ∏ i, (if f i = g i then (1 : ℂ) else 0) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

section ProdB

variable {m : ℕ} (B : Fin m → ι → ι → ℂ)

/-- Product basis vectors. -/
def e (σ : Fin m → ι) : (Fin m → ι) → ℂ := fun x => ∏ j, B j (σ j) (x j)

/-- Coefficient of `v` along `e σ`. -/
def coef (σ : Fin m → ι) (v : (Fin m → ι) → ℂ) : ℂ := ∑ x, star (e B σ x) * v x

lemma e_unitary (hBun : ∀ j x y, ∑ i, B j i x * star (B j i y) = if x = y then 1 else 0)
    (x y : Fin m → ι) : ∑ σ, e B σ x * star (e B σ y) = if x = y then 1 else 0 := by
  simp only [e, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j i => B j i (x j) * star (B j i (y j)))]
  simp only [hBun]
  exact prod_ite_eq_funB x y

lemma e_orth (hBon : ∀ j i i', ∑ x, star (B j i x) * B j i' x = if i = i' then 1 else 0)
    (σ σ' : Fin m → ι) : ∑ x, star (e B σ x) * e B σ' x = if σ = σ' then 1 else 0 := by
  simp only [e, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x => star (B j (σ j) x) * B j (σ' j) x)]
  simp only [hBon]
  exact prod_ite_eq_funB σ σ'

lemma expand (hBun : ∀ j x y, ∑ i, B j i x * star (B j i y) = if x = y then 1 else 0)
    (v : (Fin m → ι) → ℂ) (x : Fin m → ι) : v x = ∑ σ, coef B σ v * e B σ x := by
  simp only [coef, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ y, ∑ σ, star (e B σ y) * v y * e B σ x = v y * (if x = y then 1 else 0) := by
    intro y
    rw [← e_unitary B hBun x y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma coef_add (σ : Fin m → ι) (v w : (Fin m → ι) → ℂ) :
    coef B σ (v + w) = coef B σ v + coef B σ w := by
  simp only [coef, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma coef_smul (σ : Fin m → ι) (c : ℂ) (v : (Fin m → ι) → ℂ) :
    coef B σ (c • v) = c * coef B σ v := by
  simp only [coef, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end ProdB


lemma sum_factor {m : ℕ} (j0 : Fin m) (c : ι) (f : ι → ℂ) (g : (Fin m → ι) → ℂ)
    (hg : ∀ x z, g (Function.update x j0 z) = g x) (hf : ∑ z, f z = 0) :
    ∑ x : Fin m → ι, f (x j0) * g x = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin m → ι => x j0) (fun x => f (x j0) * g x)]
  have hC : ∀ z, ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), f (x j0) * g x =
      f z * ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = c), g x := by
    intro z
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), f (x j0) * g x =
        f z * ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), g x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    rw [h1]
    have hsame : ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = z), g x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => x j0 = c), g x := by
      refine Finset.sum_nbij' (fun x : Fin m → ι => Function.update x j0 c)
        (fun x : Fin m → ι => Function.update x j0 z) ?_ ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x _; simp
      · intro x hx
        have := (Finset.mem_filter.mp hx).2
        funext j
        by_cases hj : j = j0
        · subst hj; simp [this]
        · simp [hj]
      · intro x hx
        have := (Finset.mem_filter.mp hx).2
        funext j
        by_cases hj : j = j0
        · subst hj; simp [this]
        · simp [hj]
      · intro x _
        exact (hg x c).symm
    rw [hsame]
  simp only [hC]
  rw [← Finset.sum_mul, hf, zero_mul]


end Basis

section Defect

/-- Positions of the two blocks of the site splitting. -/
def idx1 {n m k : ℕ} (h : n = m + k) (j : Fin m) : Fin n := (finCongr h).symm (Fin.castAdd k j)

def idx2 {n m k : ℕ} (h : n = m + k) (l : Fin k) : Fin n := (finCongr h).symm (Fin.natAdd m l)

lemma idx1_injective {n m k : ℕ} (h : n = m + k) : Function.Injective (idx1 h) := by
  intro j j' hj
  have := (finCongr h).symm.injective hj
  exact Fin.castAdd_injective _ _ this

lemma prod_splitAt {n m r : ℕ} (h : n = m + r) (F : Fin n → ℂ) :
    ∏ i, F i = (∏ j, F (idx1 h j)) * ∏ k, F (idx2 h k) := by
  subst h
  rw [Fin.prod_univ_add]
  rfl

lemma exists_perm_avoid {n m k : ℕ} (h : n = m + k) (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∃ π : Equiv.Perm (Fin n), ∀ j, π (idx1 h j) ∉ S := by
  classical
  let P : Finset (Fin n) := Finset.univ.image (idx1 h)
  have hPcard : P.card = m := by
    rw [Finset.card_image_of_injective _ (idx1_injective h)]
    simp
  have hSc : m ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨Q, hQS, hQcard⟩ := Finset.exists_subset_card_eq hSc
  have hcard : Fintype.card {x // x ∈ P} = Fintype.card {x // x ∈ Q} := by
    simp [hPcard, hQcard]
  let e : {x // x ∈ P} ≃ {x // x ∈ Q} := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, fun j => ?_⟩
  have hj : idx1 h j ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [Equiv.extendSubtype_apply_of_mem e _ hj]
  have := (e ⟨idx1 h j, hj⟩).2
  exact Finset.mem_compl.mp (hQS this)


lemma permMat_mulVec_apply {c : Type} [Fintype c] [DecidableEq c] {r : ℕ} (π : Equiv.Perm (Fin r))
    (f : (Fin r → c) → ℂ) (Z : Fin r → c) : (permMat (c := c) π *ᵥ f) Z = f (Z ∘ π) := by
  simp [permMat, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']

lemma e_mem_defect {ι : Type} [Fintype ι] [DecidableEq ι] (B' : ι → ι → ℂ) (θ' : ι → ℂ) (i0 : ι)
    (hB0 : B' i0 = θ') (m r : ℕ) (hrm : r ≤ m) (τ : Fin m → ι)
    (hτ : (Finset.univ.filter (fun i => τ i ≠ i0)).card ≤ r) :
    e (fun _ : Fin m => B') τ ∈ defectSet m (m - r) θ' := by
  classical
  have hmr : m = (m - r) + r := by omega
  obtain ⟨π, hπ⟩ := exists_perm_avoid hmr (Finset.univ.filter (fun i => τ i ≠ i0)) hτ
  refine ⟨r, hmr, π, fun y => ∏ l, B' (τ (π (idx2 hmr l))) (y l), ?_⟩
  funext Z
  rw [permMat_mulVec_apply]
  simp only [e]
  rw [← Equiv.prod_comp π (fun t => B' (τ t) (Z t)), prod_splitAt hmr]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := hπ j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
  rw [h1, hB0]
  rfl

end Defect

section Ext2

variable {n m k s : ℕ} (h : n = m * k + s)
variable {E0 ιE ιD : Type} [Fintype E0] [DecidableEq E0] [Fintype ιE] [DecidableEq ιE]
  [Fintype ιD] [DecidableEq ιD]
variable (KE : ιE → Matrix (Fin k → a) q ℂ) (KD : ιD → Matrix q (Fin k → b) ℂ) (φ : a → ℂ)

/-- The block functional `U ↦ ⟨B'_c, Wb · U⟩`. -/
noncomputable def gb (B' : (q × q) × (ιD × (Fin k → E0) × ιE) → (q × q) × (ιD × (Fin k → E0) × ιE) → ℂ)
    (c : (q × q) × (ιD × (Fin k → E0) × ιE)) (U : Fin k → (b × a) × E0) : ℂ :=
  ∑ z, star (B' c z) * Wb KE KD z U

lemma coef_Gp (B' : (q × q) × (ιD × (Fin k → E0) × ιE) → (q × q) × (ιD × (Fin k → E0) × ιE) → ℂ)
    (τ : Fin m → (q × q) × (ιD × (Fin k → E0) × ιE)) (p : Fin s → b × E0)
    (w : (Fin n → (b × a) × E0) → ℂ) :
    coef (fun _ => B') τ (Gp h KE KD φ p *ᵥ w) =
      ∑ u, ((∏ i, gb KE KD B' (τ i) ((blockEquiv h _ u).1 i)) *
        ∏ j, padf φ (p j) ((blockEquiv h _ u).2 j)) * w u := by
  simp only [coef, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [gb, e, Gp, Matrix.of_apply, star_prod]
  rw [Fintype.prod_sum (fun i z => star (B' (τ i) z) * Wb KE KD z ((blockEquiv h _ u).1 i))]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma gb_theta (B' : (q × q) × (ιD × (Fin k → E0) × ιE) → (q × q) × (ιD × (Fin k → E0) × ιE) → ℂ)
    (θ0 : (b × a) × E0 → ℂ)
    (hBon : ∀ c c', ∑ z, star (B' c z) * B' c' z = if c = c' then 1 else 0)
    (i0' : (q × q) × (ιD × (Fin k → E0) × ιE)) (hB0 : B' i0' = thetaB KE KD θ0)
    (c : (q × q) × (ιD × (Fin k → E0) × ιE)) :
    ∑ U : Fin k → (b × a) × E0, gb KE KD B' c U * ∏ j, θ0 (U j) = if c = i0' then 1 else 0 := by
  rw [← hBon c i0', hB0]
  simp only [gb, thetaB, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun U _ => ?_
  ring

lemma bEsymm_inl {T : Type} (U : Fin m → Fin k → T) (P : Fin s → T) (i : Fin m) (j : Fin k) :
    (blockEquiv h T).symm (U, P) ((bidx h).symm (Sum.inl (i, j))) = U i j := by
  have := blockEquiv_fst h ((blockEquiv h T).symm (U, P)) i j
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

lemma bEsymm_inr {T : Type} (U : Fin m → Fin k → T) (P : Fin s → T) (j : Fin s) :
    (blockEquiv h T).symm (U, P) ((bidx h).symm (Sum.inr j)) = P j := by
  have := blockEquiv_snd h ((blockEquiv h T).symm (U, P)) j
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

lemma bEsymm_agree {T : Type} (i0 : Fin m) (U : Fin m → Fin k → T) (Y : Fin k → T) (P : Fin s → T)
    (t : Fin n) (ht : ∀ j, t ≠ (bidx h).symm (Sum.inl (i0, j))) :
    (blockEquiv h T).symm (Function.update U i0 Y, P) t = (blockEquiv h T).symm (U, P) t := by
  obtain ⟨x, rfl⟩ : ∃ x, (bidx h).symm x = t := ⟨bidx h t, by simp⟩
  rcases x with ⟨i, j⟩ | j
  · have hi : i ≠ i0 := by
      rintro rfl
      exact ht j rfl
    rw [bEsymm_inl, bEsymm_inl, Function.update_of_ne hi]
  · rw [bEsymm_inr, bEsymm_inr]

lemma idx_cover {N p r : ℕ} (hh : N = p + r) (t : Fin N) :
    (∃ l, idx1 hh l = t) ∨ (∃ l, idx2 hh l = t) := by
  obtain ⟨t', rfl⟩ : ∃ t', (finCongr hh).symm t' = t := ⟨finCongr hh t, by simp⟩
  induction t' using Fin.addCases with
  | left l => exact Or.inl ⟨l, rfl⟩
  | right l => exact Or.inr ⟨l, rfl⟩

lemma defect_vanish
    (B' : (q × q) × (ιD × (Fin k → E0) × ιE) → (q × q) × (ιD × (Fin k → E0) × ιE) → ℂ)
    (θ0 : (b × a) × E0 → ℂ)
    (hBon : ∀ c c', ∑ z, star (B' c z) * B' c' z = if c = c' then 1 else 0)
    (i0' : (q × q) × (ιD × (Fin k → E0) × ιE)) (hB0 : B' i0' = thetaB KE KD θ0)
    (p : Fin s → b × E0) (τ : Fin m → (q × q) × (ιD × (Fin k → E0) × ιE)) (r : ℕ)
    (hτ : r < (Finset.univ.filter (fun i => τ i ≠ i0')).card) (hrn : r ≤ n) (hm : 1 ≤ m)
    (x0 : (b × a) × E0) (w : (Fin n → (b × a) × E0) → ℂ) (hw : w ∈ defectSet n (n - r) θ0) :
    ∑ u, ((∏ i, gb KE KD B' (τ i) ((blockEquiv h _ u).1 i)) *
        ∏ j, padf φ (p j) ((blockEquiv h _ u).2 j)) * w u = 0 := by
  classical
  obtain ⟨k', hk, π, ω, rfl⟩ := hw
  have hk' : k' = r := by omega
  set F := Finset.univ.image (fun l => π (idx2 hk l)) with hF
  have hFc : F.card ≤ r := (Finset.card_image_le).trans (by simp [hk'])
  let gidx : Fin n → Fin m := fun t => Sum.elim (fun ij => ij.1) (fun _ => ⟨0, by omega⟩) (bidx h t)
  set Bm := Finset.univ.filter (fun i => ∃ j, (bidx h).symm (Sum.inl (i, j)) ∈ F) with hBmdef
  have hBm : Bm ⊆ F.image gidx := by
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨_, hj, by simp [gidx]⟩
  have hBmc : Bm.card ≤ r := (Finset.card_le_card hBm).trans (Finset.card_image_le.trans hFc)
  obtain ⟨i0, hi0τ, hi0B⟩ : ∃ i0, τ i0 ≠ i0' ∧ i0 ∉ Bm := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.univ.filter (fun i => τ i ≠ i0') ⊆ Bm :=
      fun i hi => hcon i (Finset.mem_filter.mp hi).2
    have := Finset.card_le_card hsub
    omega
  have hav : ∀ j l, π (idx2 hk l) ≠ (bidx h).symm (Sum.inl (i0, j)) := by
    intro j l hjl
    apply hi0B
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hjl⟩⟩
  set G := Finset.univ.image (fun l => π (idx1 hk l)) with hG
  set B0 := Finset.univ.image (fun j => (bidx h).symm (Sum.inl (i0, j))) with hB0def
  have hB0G : B0 ⊆ G := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    rcases idx_cover hk (π.symm ((bidx h).symm (Sum.inl (i0, j)))) with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hl]; simp⟩
    · exfalso
      exact hav j l (by rw [hl]; simp)
  have hinj1 : Set.InjOn (fun l => π (idx1 hk l)) (Finset.univ : Finset (Fin (n - r))) :=
    fun l _ l' _ hll' => idx1_injective hk (π.injective hll')
  have hinjB : Set.InjOn (fun j => (bidx h).symm (Sum.inl (i0, j))) (Finset.univ : Finset (Fin k)) := by
    intro j _ j' _ hjj'
    have := (bidx h).symm.injective hjj'
    simpa using this
  -- factorization of the defect vector
  have hwf : ∀ u : Fin n → (b × a) × E0,
      (permMat (c := (b × a) × E0) π *ᵥ fun x => (∏ i, θ0 ((splitAt hk ((b × a) × E0) x).1 i)) *
        ω (splitAt hk ((b × a) × E0) x).2) u =
      (∏ j, θ0 (u ((bidx h).symm (Sum.inl (i0, j))))) *
        ((∏ t ∈ G \ B0, θ0 (u t)) * ω (fun l => u (π (idx2 hk l)))) := by
    intro u
    rw [permMat_mulVec_apply]
    have e1 : (∏ i, θ0 ((splitAt hk ((b × a) × E0) (u ∘ π)).1 i)) = ∏ t ∈ G, θ0 (u t) := by
      rw [hG, Finset.prod_image hinj1]
      rfl
    rw [e1, ← Finset.prod_sdiff hB0G, hB0def, Finset.prod_image hinjB]
    rw [show (splitAt hk ((b × a) × E0) (u ∘ π)).2 = fun l => u (π (idx2 hk l)) from rfl]
    ring
  simp only [hwf]
  -- reindex over blocks
  rw [← Equiv.sum_comp (blockEquiv h ((b × a) × E0)).symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun P _ => ?_
  have hsf := sum_factor (ι := Fin k → (b × a) × E0) i0 (fun _ => x0)
    (fun Y => gb KE KD B' (τ i0) Y * ∏ j, θ0 (Y j))
    (fun U => ((∏ i ∈ Finset.univ.erase i0, gb KE KD B' (τ i) (U i)) *
        ∏ j, padf φ (p j) (P j)) *
      ((∏ t ∈ G \ B0, θ0 ((blockEquiv h _).symm (U, P) t)) *
        ω (fun l => (blockEquiv h _).symm (U, P) (π (idx2 hk l)))))
    ?_ ?_
  · rw [← hsf]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [Equiv.apply_symm_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => gb KE KD B' (τ i) (U i)) (Finset.mem_univ i0)]
    simp only [bEsymm_inl]
    ring
  · intro U Y
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · congr 1
      · refine Finset.prod_congr rfl fun t ht => ?_
        rw [bEsymm_agree h i0 U Y P t]
        intro j htj
        apply (Finset.mem_sdiff.mp ht).2
        rw [htj, hB0def]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · congr 1
        funext l
        rw [bEsymm_agree h i0 U Y P _ (fun j => hav j l)]
  · rw [gb_theta KE KD B' θ0 hBon i0' hB0, if_neg hi0τ]

lemma Gp_span
    (B' : (q × q) × (ιD × (Fin k → E0) × ιE) → (q × q) × (ιD × (Fin k → E0) × ιE) → ℂ)
    (θ0 : (b × a) × E0 → ℂ)
    (hBon : ∀ c c', ∑ z, star (B' c z) * B' c' z = if c = c' then 1 else 0)
    (hBun : ∀ x y, ∑ c, B' c x * star (B' c y) = if x = y then 1 else 0)
    (i0' : (q × q) × (ιD × (Fin k → E0) × ιE)) (hB0 : B' i0' = thetaB KE KD θ0)
    (p : Fin s → b × E0) (r : ℕ) (hrm : r ≤ m) (hrn : r ≤ n) (hm : 1 ≤ m)
    (x0 : (b × a) × E0) (w : (Fin n → (b × a) × E0) → ℂ)
    (hw : w ∈ Submodule.span ℂ (defectSet n (n - r) θ0)) :
    Gp h KE KD φ p *ᵥ w ∈ Submodule.span ℂ (defectSet m (m - r) (thetaB KE KD θ0)) := by
  classical
  have hexp : Gp h KE KD φ p *ᵥ w =
      ∑ τ, coef (fun _ => B') τ (Gp h KE KD φ p *ᵥ w) • e (fun _ : Fin m => B') τ := by
    funext Z
    rw [expand (fun _ : Fin m => B') (fun _ => hBun) (Gp h KE KD φ p *ᵥ w) Z]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hexp]
  refine Submodule.sum_mem _ fun τ _ => ?_
  by_cases hτ : (Finset.univ.filter (fun i => τ i ≠ i0')).card ≤ r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      (e_mem_defect B' (thetaB KE KD θ0) i0' hB0 m r hrm τ hτ))
  · push Not at hτ
    have hc : coef (fun _ => B') τ (Gp h KE KD φ p *ᵥ w) = 0 := by
      clear hexp
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rw [coef_Gp]
        exact defect_vanish h KE KD φ B' θ0 hBon i0' hB0 p τ r hτ hrn hm x0 x hx
      | zero => simp [coef]
      | add x y _ _ hx hy => rw [Matrix.mulVec_add, coef_add, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.mulVec_smul, coef_smul, hx, mul_zero]
    rw [hc, zero_smul]
    exact Submodule.zero_mem _

end Ext2

end L3

open ExB in
/-- Lemma 3, Eqs. (144)-(145), p. 26 (stability under block coding): for `Φ ∈ CPTP(A, B)`,
`ℰ ∈ CPTP(Q, A^k)`, `𝒟 ∈ CPTP(B^k, Q)`, `Λ = 𝒟 ∘ Φ^{⊗k} ∘ ℰ`, `n = m k + s` with `0 ≤ s < k`,
an `(n r)`-Choi-almost-iid channel `𝒩^{(n)}` along `Φ` with `r ≤ m`, and a pure state `φ_A`, the
induced channel `ℳ^{(m)}(ρ) = 𝒟^{⊗m}[Tr_{B^s} 𝒩^{(n)}(ℰ^{⊗m}(ρ) ⊗ φ_A^{⊗s})]` is
`(m r)`-Choi-almost-iid along `Λ` (blocks are consecutive, the padding sites are the last `s`). -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] {q : Type} [Fintype q] [DecidableEq q]
    [Nonempty q] (Φ : SupOp a b) (hΦ : IsCPTP Φ) (k : ℕ) (E : SupOp q (Fin k → a)) (hE : IsCPTP E)
    (D : SupOp (Fin k → b) q) (hD : IsCPTP D) (n m s r : ℕ) (hm : 1 ≤ m) (hs : s < k)
    (hnms : n = m * k + s) (hrm : r ≤ m) (N : SupOp (Fin n → a) (Fin n → b))
    (hN : IsChoiAlmostIID n r Φ N) (φ : a → ℂ) (hφ : IsUnitVec φ) :
    IsChoiAlmostIID m r (fun X => D (tensorPowMap Φ k (E X)))
      (blockChannel hnms E D N φ) := by
  obtain ⟨hNc, E0, _, _, θ0, ρ0, hθ0u, hθ0tr, hρ0d, hρ0tr, hperm0, hsupp0⟩ := hN
  obtain ⟨ιE, _, KE, hKE⟩ := isKraus_of_isCPTP hE
  obtain ⟨ιD, _, KD, hKD⟩ := isKraus_of_isCPTP hD
  letI : DecidableEq ιE := Classical.decEq _
  letI : DecidableEq ιD := Classical.decEq _
  obtain ⟨ιN, _, KN, hKN⟩ := isKraus_of_isCPTP hNc
  obtain ⟨ιΦ, _, KΦ, hKΦ⟩ := isKraus_of_isCPTP hΦ
  have ha : (Fintype.card a : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨ιM, _, KM, hKM⟩ := L3.isKraus_block hnms hKE hKD hKN φ hφ
  have hKΛ := L3.isKraus_comp (L3.isKraus_comp hKE (isKraus_tensorPowMap hKΦ k)) hKD
  have hθ0 : ∀ p p', ∑ e, θ0 (p, e) * star (θ0 (p', e)) = choi Φ p p' := by
    intro p p'
    have := congrFun (congrFun hθ0tr p) p'
    simpa [WildeQIT.partialTraceRight, ketBra, Matrix.vecMulVec_apply] using this
  have hptr := L3.ptr_thetaB KE KD ha Φ E D hKE hKD θ0 hθ0
  have hθ'u : IsUnitVec (L3.thetaB KE KD θ0) := by
    have h1 := (choi_psd_trace hKΛ).2
    rw [← hptr] at h1
    simp only [Matrix.trace, Matrix.diag, WildeQIT.partialTraceRight, ketBra, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply] at h1
    rw [IsUnitVec, dotProduct, Fintype.sum_prod_type, ← h1]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.star_apply]
    ring
  obtain ⟨i0'⟩ : Nonempty ((q × q) × (ιD × (Fin k → E0) × ιE)) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hθ'u
    simp [IsUnitVec, dotProduct] at this
  obtain ⟨x0⟩ : Nonempty ((b × a) × E0) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hθ0u
    simp [IsUnitVec, dotProduct] at this
  obtain ⟨B', hB0, hBon, hBun⟩ := L3.vec_basis (L3.thetaB KE KD θ0) hθ'u i0'
  have hk1 : 1 ≤ k := by omega
  have hrn : r ≤ n := by
    have : m ≤ m * k := Nat.le_mul_of_pos_right m hk1
    omega
  have htr : trEn (L3.rhoExt hnms KE KD φ ρ0) = choiSites (blockChannel hnms E D N φ) := by
    ext Zs Ws
    exact L3.ext_trEn_eq hnms KE KD φ ha hq E D N KN hKE hKD hKN ρ0 hρ0tr Zs Ws
  refine ⟨isCPTP_of_isKraus hKM, _, inferInstance, inferInstance, L3.thetaB KE KD θ0,
    L3.rhoExt hnms KE KD φ ρ0, hθ'u, hptr, ?_, htr, ?_, ?_⟩
  · refine ⟨Matrix.posSemidef_sum _ fun p _ => hρ0d.1.mul_mul_conjTranspose_same _, ?_⟩
    rw [← trace_trEn, htr]
    exact (choiSites_psd_trace hKM).2
  · intro σ
    simp only [L3.rhoExt, permConj, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc := L3.Gp_perm hnms KE KD φ σ p
    have hc' : (L3.Gp hnms KE KD φ p)ᴴ *
        (permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ)ᴴ =
        (permMat (c := (b × a) × E0) (L3.piB hnms σ))ᴴ * (L3.Gp hnms KE KD φ p)ᴴ := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc]
    have h0 : permMat (c := (b × a) × E0) (L3.piB hnms σ) * ρ0 *
        (permMat (c := (b × a) × E0) (L3.piB hnms σ))ᴴ = ρ0 := hperm0 (L3.piB hnms σ)
    calc permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ *
          (L3.Gp hnms KE KD φ p * ρ0 * (L3.Gp hnms KE KD φ p)ᴴ) *
          (permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ)ᴴ
        = (permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ * L3.Gp hnms KE KD φ p) * ρ0 *
          ((L3.Gp hnms KE KD φ p)ᴴ * (permMat (c := (q × q) × (ιD × (Fin k → E0) × ιE)) σ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (L3.Gp hnms KE KD φ p * permMat (c := (b × a) × E0) (L3.piB hnms σ)) * ρ0 *
          ((permMat (c := (b × a) × E0) (L3.piB hnms σ))ᴴ * (L3.Gp hnms KE KD φ p)ᴴ) := by
          rw [hc, hc']
      _ = L3.Gp hnms KE KD φ p * (permMat (c := (b × a) × E0) (L3.piB hnms σ) * ρ0 *
          (permMat (c := (b × a) × E0) (L3.piB hnms σ))ᴴ) * (L3.Gp hnms KE KD φ p)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = L3.Gp hnms KE KD φ p * ρ0 * (L3.Gp hnms KE KD φ p)ᴴ := by rw [h0]
  · rintro v ⟨x, rfl⟩
    show L3.rhoExt hnms KE KD φ ρ0 *ᵥ x ∈ _
    simp only [L3.rhoExt, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact L3.Gp_span hnms KE KD φ B' θ0 hBon hBun i0' hB0 p r hrm hrn hm x0 _ (hsupp0 ⟨_, rfl⟩)

