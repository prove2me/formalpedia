-- Prove2me | solution 1 for ChoiAlmostIID.example_b
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:49:53.670484+00:00
-- url     : https://prove2.me/submissions/1c087e35-55c3-499a-a689-89a65c4d3422

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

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

end ExB

open ExB in
/-- Example (b) (Section 3.2), Eq. (60), p. 14 (permutation-averaged defects): for every `n ≥ 1`,
`r ≤ n` and every channel `𝒟^{(r)} ∈ CPTP(A^r, B^r)`,
`𝒩 = (1/n!) Σ_{π ∈ S_n} 𝒰^π_{B^n} ∘ (Φ^{⊗(n−r)} ⊗ 𝒟^{(r)}) ∘ 𝒰^{π,†}_{A^n}` is
`(n r)`-Choi-almost-iid along `Φ` (`Φ^{⊗(n−r)}` on the first `n − r` sites, `𝒟^{(r)}` on the last
`r`). -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) (D : SupOp (Fin r → a) (Fin r → b)) (hD : IsCPTP D) :
    IsChoiAlmostIID n r Φ (defectMixture Φ hr D) := by
  classical
  obtain ⟨ιΦ, _, K, hK⟩ := isKraus_of_isCPTP hΦ
  obtain ⟨ιD, _, M, hM⟩ := isKraus_of_isCPTP hD
  have hF := isKraus_liftSplit (Nat.sub_add_cancel hr).symm
    (isKraus_tensorMap (isKraus_tensorPowMap hK (n - r)) hM)
  have hMix := isKraus_mixture hF
  have hCPTP : IsCPTP (defectMixture Φ hr D) := isCPTP_of_isKraus hMix
  refine ⟨hCPTP, ?_⟩
  -- purifications of the Choi states
  have hJΦ := choi_psd_trace hK
  have hJD := choiSites_psd_trace hM
  obtain ⟨R, hR⟩ := psd_factor (choi Φ) hJΦ.1
  obtain ⟨RD, hRD⟩ := psd_factor (choiSites D) hJD.1
  let θ : (b × a) × (b × a) → ℂ := fun p => R p.1 p.2
  let ψ : (Fin r → (b × a) × (b × a)) → ℂ := fun z => RD (fun i => (z i).1) (fun i => (z i).2)
  have hθ : ∀ p p', ∑ x, θ (p, x) * star (θ (p', x)) = choi Φ p p' := by
    intro p p'
    rw [hR]
    simp [Matrix.mul_apply, θ, Matrix.conjTranspose_apply]
  have hψ : ∀ u v, ∑ x : Fin r → b × a, ψ (fun i => (u i, x i)) * star (ψ (fun i => (v i, x i))) =
      choiSites D u v := by
    intro u v
    rw [hRD]
    simp [Matrix.mul_apply, ψ, Matrix.conjTranspose_apply]
  let Ψ : (Fin n → (b × a) × (b × a)) → ℂ := fun z =>
    (∏ i, θ ((splitAt (Nat.sub_add_cancel hr).symm ((b × a) × (b × a)) z).1 i)) *
      ψ (splitAt (Nat.sub_add_cancel hr).symm ((b × a) × (b × a)) z).2
  let ρext : Matrix (Fin n → (b × a) × (b × a)) (Fin n → (b × a) × (b × a)) ℂ :=
    ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π (ketBra Ψ Ψ)
  -- the partial trace of the extension is the Choi state of the mixture
  have htrEn : trEn ρext = choiSites (defectMixture Φ hr D) := by
    have h1 := trEn_ketBra_split (Nat.sub_add_cancel hr).symm θ ψ (choi Φ) (choiSites D) hθ hψ
    have h2 : choiSites (defectMixture Φ hr D) = ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n),
        permConj π (choiSites (liftSplit (Nat.sub_add_cancel hr).symm
          (tensorMap (tensorPowMap Φ (n - r)) D))) := choiSites_mixture _
    rw [h2, choiSites_liftSplit, trEn_smul_sum]
    simp only [trEn_permConj]
    rw [h1]
  refine ⟨b × a, inferInstance, inferInstance, θ, ρext, ?_, ?_, ?_, htrEn, ?_, ?_⟩
  · -- unit vector
    show ∑ p, star (θ p) * θ p = 1
    rw [Fintype.sum_prod_type]
    have : ∀ p : b × a, ∑ x : b × a, star (θ (p, x)) * θ (p, x) = choi Φ p p := by
      intro p
      rw [← hθ p p]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    simp only [this]
    exact hJΦ.2
  · -- purification
    ext p p'
    simp only [WildeQIT.partialTraceRight, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    exact hθ p p'
  · -- density operator
    refine ⟨?_, ?_⟩
    · refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun π _ => ?_) ?_
      · rw [permConj_ketBra']
        exact Matrix.posSemidef_vecMulVec_self_star _
      · rw [inv_nonneg]
        exact_mod_cast Nat.zero_le _
    · rw [← trace_trEn, htrEn]
      exact (choiSites_psd_trace hMix).2
  · -- permutation invariance
    intro σ
    have key : ∀ X : Matrix (Fin n → (b × a) × (b × a)) (Fin n → (b × a) × (b × a)) ℂ,
        permConj σ (((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π X) =
          ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π X := by
      intro X
      have hlin : permConj σ (((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π X) =
          ((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj σ (permConj π X) := by
        simp only [permConj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      have hsum : ∑ π : Equiv.Perm (Fin n), permConj σ (permConj π X) =
          ∑ π : Equiv.Perm (Fin n), permConj π X := by
        simp only [permConj_permConj]
        exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π => permConj π X)
      rw [hlin, hsum]
    exact key (ketBra Ψ Ψ)
  · -- support
    rintro v ⟨w, rfl⟩
    rw [Matrix.toLin'_apply]
    show (((n.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin n), permConj π (ketBra Ψ Ψ)) *ᵥ w ∈ _
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => ?_)
    rw [permConj_ketBra', ketBra, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨r, (Nat.sub_add_cancel hr).symm, π, ψ, rfl⟩
