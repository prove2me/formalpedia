-- Prove2me | solution 1 for ChoiAlmostIID.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:02:51.12566+00:00
-- url     : https://prove2.me/submissions/ef8d4fee-d28b-4b70-a18c-f1295c27dec2

import Mathlib
import Definitions.hex_24.hex_ec.Def_ChoiAlmostIID_Capacity
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions
import Theorems.hex_49.hex_02.Thm_ChoiAlmostIID_example_a
import Theorems.hex_d0.hex_b6.Thm_ChoiAlmostIID_lemma_3
import Theorems.hex_ff.hex_71.Thm_ChoiAlmostIID_corollary_1
import Theorems.hex_e1.hex_b2.Thm_ChoiAlmostIID_proposition_4

open Matrix Filter Topology
open scoped ComplexOrder ENNReal Kronecker

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace T1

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


lemma trace_kraus {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    (f X).trace = X.trace := by
  rw [hK.1, Matrix.trace_sum]
  simp only [Matrix.trace_mul_comm (K _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK.2, Matrix.one_mul]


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

variable {q : Type} [Fintype q] [DecidableEq q]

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

@[simp] lemma star_ite_zero {P : Prop} [Decidable P] (x : ℂ) :
    star (if P then x else 0) = if P then star x else 0 := by
  split_ifs <;> simp

/-- A Kraus map is determined by its values on matrix units. -/
lemma kraus_expand {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (X : Matrix α α ℂ) :
    f X = ∑ x, ∑ x', X x x' • f (Matrix.single x x' 1) := by
  simp only [hK.1]
  rw [Finset.sum_congr rfl fun i _ => conj_eq_sum_single (K i) X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.smul_sum]

/-- The preparation channel `X ↦ Σ_c X_{cc} ρ_c`. -/
noncomputable def prepMap {q α : Type} [Fintype q] (ρ : q → Matrix α α ℂ) : SupOp q α :=
  fun X => ∑ c, X c c • ρ c

lemma isKraus_prep {q α : Type} [Fintype q] [DecidableEq q] [Fintype α] [DecidableEq α]
    (ρ : q → Matrix α α ℂ) (hρ : ∀ c, WildeQIT.IsDensityOperator (ρ c)) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix α q ℂ), IsKraus (prepMap ρ) K := by
  choose R hR using fun c => psd_factor (ρ c) (hρ c).1
  refine ⟨q × α, inferInstance,
    fun p => Matrix.of fun u c' => if c' = p.1 then R p.1 u p.2 else 0, ?_, ?_⟩
  · intro X
    ext u u'
    simp only [prepMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hR c]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, star_ite_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · ext x x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_ite_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single x (fun c _ hc => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun u _ => by rw [if_neg (Ne.symm hc)]; simp) (by simp)]
    by_cases hxx : x = x'
    · subst hxx
      simp only [if_pos rfl]
      have h1 := (hρ x).2
      rw [hR x] at h1
      rw [← h1]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [if_true]
      ring
    · rw [if_neg hxx]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg (Ne.symm hxx)]; simp

/-- The measurement channel `Y ↦ Σ_c Tr(D_c Y) |c⟩⟨c|`. -/
noncomputable def measMap {q β : Type} [Fintype q] [DecidableEq q] [Fintype β]
    (Dc : q → Matrix β β ℂ) : SupOp β q :=
  fun Y => ∑ c, (Dc c * Y).trace • Matrix.single c c 1

lemma isKraus_meas {q β : Type} [Fintype q] [DecidableEq q] [Fintype β] [DecidableEq β]
    (Dc : q → Matrix β β ℂ) (hpsd : ∀ c, (Dc c).PosSemidef) (hsum : ∑ c, Dc c = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix q β ℂ), IsKraus (measMap Dc) K := by
  choose R hR using fun c => psd_factor (Dc c) (hpsd c)
  refine ⟨q × β, inferInstance,
    fun p => Matrix.of fun c' u => if c' = p.1 then star (R p.1 u p.2) else 0, ?_, ?_⟩
  · intro Y
    ext c1 c2
    simp only [measMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_ite_zero,
      ite_mul, zero_mul, mul_ite, mul_zero, star_star]
    by_cases h12 : c1 = c2
    · subst h12
      rw [Finset.sum_eq_single c1 (fun c _ hc => by simp [hc]) (by simp)]
      rw [Finset.sum_eq_single c1 (fun c _ hc => by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [Ne.symm hc]) (by simp)]
      simp only [and_self, if_true, mul_one, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hR c1]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    · rw [Finset.sum_eq_zero (fun c _ => by
        by_cases h : c1 = c
        · subst h; simp [h12]
        · simp [Ne.symm h])]
      refine (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases h : c1 = c
      · subst h; simp [Ne.symm h12]
      · simp [h]
  · rw [← hsum]
    ext u u'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_ite_zero, ite_mul, zero_mul, mul_ite, mul_zero, star_star,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hR c]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Every channel has a minimal Stinespring isometry. -/
lemma exists_minimal_stinespring [Nonempty a] (f : SupOp a b) (hf : IsCPTP f) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (V : Matrix (b × E) a ℂ),
      IsMinimalStinespring f V := by
  obtain ⟨ι, _, K, hK⟩ := isKraus_of_isCPTP hf
  have hJ := (choi_psd_trace hK).1
  have hspec := hJ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  set U : Matrix (b × a) (b × a) ℂ := (hJ.1.eigenvectorUnitary : Matrix (b × a) (b × a) ℂ) with hU
  set lam := hJ.1.eigenvalues with hlam
  have hent : ∀ p p', choi f p p' = ∑ i, U p i * (lam i : ℂ) * star (U p' i) := by
    intro p p'
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Function.comp_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rfl
  have hca : (Fintype.card a : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hf1 : ∀ x x' y y', f (Matrix.single x x' 1) y y' =
      ∑ i, ((Fintype.card a : ℝ) * lam i : ℝ) * (U (y, x) i * star (U (y', x') i)) := by
    intro x x' y y'
    have := hent (y, x) (y', x')
    simp only [choi, Matrix.of_apply] at this
    have h2 : f (Matrix.single x x' 1) y y' = (Fintype.card a : ℂ) *
        (((Fintype.card a : ℂ))⁻¹ * f (Matrix.single x x' 1) y y') := by
      rw [← mul_assoc, mul_inv_cancel₀ hca, one_mul]
    rw [h2, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  let E := {i : b × a // lam i ≠ 0}
  let V : Matrix (b × E) a ℂ := Matrix.of fun p x =>
    ((Real.sqrt ((Fintype.card a : ℝ) * lam p.2.1) : ℝ) : ℂ) * U (p.1, x) p.2.1
  have hsq : ∀ i, ((Real.sqrt ((Fintype.card a : ℝ) * lam i) : ℝ) : ℂ) *
      star ((Real.sqrt ((Fintype.card a : ℝ) * lam i) : ℝ) : ℂ) =
      (((Fintype.card a : ℝ) * lam i : ℝ) : ℂ) := by
    intro i
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (hJ.eigenvalues_nonneg i))]
  have hkey : ∀ x x' y y', ∑ e : E, V (y, e) x * star (V (y', e) x') =
      f (Matrix.single x x' 1) y y' := by
    intro x x' y y'
    rw [hf1]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => lam i ≠ 0)]
    have h0 : ∑ i : {i // ¬ lam i ≠ 0}, (((Fintype.card a : ℝ) * lam i.1 : ℝ) : ℂ) *
        (U (y, x) i.1 * star (U (y', x') i.1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : lam i.1 = 0 := not_not.mp i.2
      rw [this]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [V, Matrix.of_apply, star_mul']
    rw [← hsq e.1]
    ring
  refine ⟨E, inferInstance, inferInstance, V, ⟨?_, ?_⟩, ?_⟩
  · -- isometry
    ext x x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    have : ∀ y, ∑ e : E, star (V (y, e) x) * V (y, e) x' = f (Matrix.single x' x 1) y y := by
      intro y
      rw [← hkey]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    simp only [this]
    have ht := trace_kraus hK (Matrix.single x' x 1)
    simp only [Matrix.trace, Matrix.diag] at ht
    rw [ht]
    by_cases hxx : x = x'
    · subst hxx
      rw [Finset.sum_eq_single x (fun i _ hi => by simp [Matrix.single_apply, Ne.symm hi]) (by simp)]
      simp
    · rw [Matrix.one_apply_ne hxx]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.single_apply]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hxx (h2.trans h1.symm)
  · intro X
    rw [kraus_expand hK X]
    ext y y'
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [← hkey, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, x']; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun e _ => ?_
    ring
  · show Fintype.card E = (choi f).rank
    rw [hJ.1.rank_eq_card_non_zero_eigs]

lemma mul_single_mul_apply2 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (K K' : Matrix β α ℂ) (u v : α) (y y' : β) :
    (K * Matrix.single u v (1 : ℂ) * K'ᴴ) y y' = K y u * star (K' y' v) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

lemma submatrix_sum' {α β γ δ ι : Type} [Fintype ι] (A : ι → Matrix α β ℂ) (r : γ → α)
    (c : δ → β) : (∑ k, A k).submatrix r c = ∑ k, (A k).submatrix r c := by
  ext; simp [Matrix.sum_apply]

/-- Hamming distance between two words. -/
def hdist {q : Type} [DecidableEq q] {m : ℕ} (x y : Fin m → q) : ℕ :=
  (Finset.univ.filter (fun j => x j ≠ y j)).card

lemma split_fst {n p k : ℕ} (h : n = p + k) {T : Type} (z : Fin n → T) (i : Fin p) :
    (splitAt h T z).1 i = z ((finCongr h).symm (Fin.castAdd k i)) := rfl

lemma split_snd {n p k : ℕ} (h : n = p + k) {T : Type} (z : Fin n → T) (l : Fin k) :
    (splitAt h T z).2 l = z ((finCongr h).symm (Fin.natAdd p l)) := rfl

lemma idx_ne {n p k : ℕ} (h : n = p + k) (i : Fin p) (l : Fin k) :
    (finCongr h).symm (Fin.castAdd k i) ≠ (finCongr h).symm (Fin.natAdd p l) := by
  intro heq
  have := congrArg Fin.val heq
  simp at this
  omega

/-- The column `K|x⟩` of an operator-defect generator lies in the defect space `𝒲`. -/
lemma col_mem_W {q E : Type} [Fintype q] [DecidableEq q] [Fintype E] [DecidableEq E]
    (V : Matrix (q × E) q ℂ) (m r : ℕ) (hr : r ≤ m) (x : Fin m → q)
    (K : Matrix (Fin m → q × E) (Fin m → q) ℂ) (hK : K ∈ opDefectSet m (m - r) V) :
    (fun y => K y x) ∈ defectSpaceW (fun j => fun p : q × E => V p (x j)) r := by
  obtain ⟨k, h, π, L, rfl⟩ := hK
  apply Submodule.subset_span
  set G : Finset (Fin m) := Finset.univ.image (fun i : Fin (m - r) => π ((finCongr h).symm (Fin.castAdd k i)))
    with hG
  have hinj : Function.Injective (fun i : Fin (m - r) => π ((finCongr h).symm (Fin.castAdd k i))) := by
    intro i i' hii
    have := π.injective hii
    have := congrArg Fin.val this
    simp at this
    exact Fin.ext this
  have hGc : (Finset.univ.image (fun i : Fin (m - r) => π ((finCongr h).symm (Fin.castAdd k i)))).card = m - r := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have hk : k = r := by omega
  have hmemF : ∀ l : Fin k, π ((finCongr h).symm (Fin.natAdd (m - r) l)) ∈ Gᶜ := by
    intro l
    rw [Finset.mem_compl, hG, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact idx_ne h i l (π.injective hi)
  refine ⟨Gᶜ, ?_, fun g => L (fun l => g ⟨π ((finCongr h).symm (Fin.natAdd (m - r) l)), hmemF l⟩)
    (fun l => x (π ((finCongr h).symm (Fin.natAdd (m - r) l)))), ?_⟩
  · rw [Finset.card_compl, hG, hGc, Fintype.card_fin]; omega
  · funext y
    simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.conjTranspose_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_ite_zero, star_one,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [compl_compl, hG, Finset.prod_image (fun i _ i' _ hii => hinj hii)]
    rfl

lemma piTensor_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (d : Fin m → ι → ℂ) :
    piTensor (fun j => Matrix.diagonal (d j)) = Matrix.diagonal (fun z => ∏ j, d j (z j)) := by
  ext z w
  simp only [piTensor, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hzw : z = w
  · subst hzw; simp
  · rw [if_neg hzw]
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ w j := by
      by_contra hc; push Not at hc; exact hzw (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- Tail bound for an almost-iid channel on a product basis input. -/
lemma tail_bound {q : Type} [Fintype q] [DecidableEq q] [Nonempty q] (Λ : SupOp q q)
    (hΛ : IsCPTP Λ) {E : Type} [Fintype E] [DecidableEq E] (V : Matrix (q × E) q ℂ)
    (hV : IsMinimalStinespring Λ V) (m r t : ℕ) (hm : 1 ≤ m) (hrt : r ≤ t) (htm : t ≤ m)
    (M : SupOp (Fin m → q) (Fin m → q)) (hM : IsChoiAlmostIID m r Λ M)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hΛη : ∀ c, 1 - η ≤ (Λ (Matrix.single c c 1) c c).re) (x : Fin m → q) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → q => t < hdist x y),
        (M (Matrix.single x x 1) y y).re ≤
      2 ^ m * (m.choose r : ℝ) * (Fintype.card (q × E) : ℝ) ^ r * η ^ (t - r + 1) := by
  obtain ⟨Next, hNcp, hNext, -, T, _, _, β, K, hβ, hβtr, -, -, hNx, hKmem⟩ :=
    corollary_1 Λ hΛ V hV m r hm (le_trans hrt htm) M hM
  obtain ⟨ιN, _, KN, hKN⟩ := isKraus_of_isCPTP hNcp
  have hρ : WildeQIT.IsDensityOperator (Next (Matrix.single x x 1)) := by
    refine ⟨?_, ?_⟩
    · rw [hKN.1]
      refine Matrix.posSemidef_sum _ fun l _ => ?_
      have : KN l * Matrix.single x x (1:ℂ) * (KN l)ᴴ =
          (Matrix.of fun y (_ : Unit) => KN l y x) * (Matrix.of fun y (_ : Unit) => KN l y x)ᴴ := by
        ext y y'
        rw [mul_single_mul_apply']
        simp [Matrix.mul_apply]
      rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
    · rw [trace_kraus hKN]
      simp [Matrix.trace, Matrix.single_apply]
  set θ : Fin m → (q × E) → ℂ := fun j p => V p (x j) with hθdef
  have hsupp : LinearMap.range (Matrix.toLin' (Next (Matrix.single x x 1))) ≤ defectSpaceW θ r := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.toLin'_apply, hNx, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun t1 _ => ?_
    rw [Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun t2 _ => ?_
    have hcol : (β t1 t2 • (K t1 * Matrix.single x x (1:ℂ) * (K t2)ᴴ)) *ᵥ v =
        (β t1 t2 * ∑ z, star (K t2 z x) * v z) • (fun y => K t1 y x) := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_single_mul_apply2,
        Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hcol]
    exact Submodule.smul_mem _ _ (col_mem_W V m r (le_trans hrt htm) x (K t1) (hKmem t1))
  have hθ : ∀ j, IsUnitVec (θ j) := by
    intro j
    have := congrFun (congrFun hV.1.1 (x j)) (x j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
    simpa [IsUnitVec, dotProduct, θ] using this
  set Tm : Fin m → Matrix (q × E) (q × E) ℂ :=
    fun j => Matrix.diagonal (fun p => if p.1 = x j then 1 else 0) with hTm
  have hT0 : ∀ j, (Tm j).PosSemidef := fun j =>
    Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
  have hT1e : ∀ j, (1 : Matrix (q × E) (q × E) ℂ) - Tm j =
      Matrix.diagonal (fun p => if p.1 = x j then 0 else 1) := by
    intro j
    ext p p'
    by_cases hpp : p = p'
    · subst hpp; simp only [hTm, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [hTm, Matrix.one_apply_ne hpp, Matrix.diagonal_apply_ne _ hpp]
  have hT1 : ∀ j, (1 - Tm j).PosSemidef := by
    intro j
    rw [hT1e j]
    exact Matrix.posSemidef_diagonal_iff.mpr fun p => by split_ifs <;> simp
  have hθT : ∀ j, 1 - η ≤ (star (θ j) ⬝ᵥ (Tm j *ᵥ θ j)).re := by
    intro j
    have h2 : (Λ (Matrix.single (x j) (x j) 1)) (x j) (x j) = star (θ j) ⬝ᵥ (Tm j *ᵥ θ j) := by
      rw [hV.1.2]
      simp only [WildeQIT.partialTraceRight, Matrix.of_apply, mul_single_mul_apply']
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, hθdef, hTm,
        Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (x j) (fun y _ hy => by simp [hy]) (by simp)]
      simp only [if_true]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [← h2]; exact hΛη (x j)
  have hP4 := proposition_4 m θ hθ Tm hT0 hT1 η hη0 hη1 hθT r t hrt htm _ hρ hsupp
  have hprod : ∀ S : Finset (Fin m), productPOVM Tm S = Matrix.diagonal (fun z =>
      ∏ j, (if j ∈ S then (if (z j).1 = x j then (0:ℂ) else 1) else (if (z j).1 = x j then 1 else 0))) := by
    intro S
    rw [← piTensor_diagonal (fun (j : Fin m) (p : q × E) => if j ∈ S then (if p.1 = x j then (0:ℂ) else 1)
      else (if p.1 = x j then 1 else 0))]
    unfold productPOVM
    congr 1
    funext j
    by_cases hj : j ∈ S
    · rw [if_pos hj, hT1e j]
      congr 1; funext p; rw [if_pos hj]
    · rw [if_neg hj]
      show Matrix.diagonal (fun p : q × E => if p.1 = x j then (1:ℂ) else 0) = _
      congr 1; funext p; rw [if_neg hj]
  have hprod2 : ∀ (S : Finset (Fin m)) (z : Fin m → q × E),
      (∏ j, (if j ∈ S then (if (z j).1 = x j then (0:ℂ) else 1) else (if (z j).1 = x j then 1 else 0))) =
      if S = Finset.univ.filter (fun j => x j ≠ (z j).1) then 1 else 0 := by
    intro S z
    split_ifs with hS
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j ∈ S
      · rw [if_pos hj]
        rw [hS, Finset.mem_filter] at hj
        rw [if_neg (fun h => hj.2 h.symm)]
      · rw [if_neg hj]
        rw [hS, Finset.mem_filter] at hj
        push Not at hj
        rw [if_pos (hj (Finset.mem_univ j)).symm]
    · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ S ↔ x j ≠ (z j).1) := by
        by_contra hc
        push Not at hc
        apply hS
        ext j
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨Finset.mem_univ j, (hc j).1 h⟩, fun h => (hc j).2 h.2⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjS : j ∈ S
      · rw [if_pos hjS]
        have : (z j).1 = x j := by
          by_contra hne; exact hj ⟨fun _ => Ne.symm hne, fun _ => hjS⟩
        rw [if_pos this]
      · rw [if_neg hjS]
        have : (z j).1 ≠ x j := by
          intro heq; exact hj ⟨fun h => absurd h hjS, fun h => absurd heq.symm h⟩
        rw [if_neg this]
  have hid : (Matrix.trace (Next (Matrix.single x x 1) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card), productPOVM Tm S)).re =
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → q => t < hdist x y), (M (Matrix.single x x 1) y y).re := by
    simp only [hprod, hprod2]
    have hdg : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => t < S.card),
        Matrix.diagonal (fun z : Fin m → q × E =>
          if S = Finset.univ.filter (fun j => x j ≠ (z j).1) then (1:ℂ) else 0) =
        Matrix.diagonal (fun z => if t < hdist x (fun j => (z j).1) then 1 else 0) := by
      ext z w
      rw [Matrix.sum_apply]
      by_cases hzw : z = w
      · subst hzw
        simp only [Matrix.diagonal_apply_eq]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist]
      · simp only [Matrix.diagonal_apply_ne _ hzw, Finset.sum_const_zero]
    rw [hdg]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero]
    rw [sum_pairs (fun z => if t < hdist x (fun j => (z j).1) then
      Next (Matrix.single x x 1) z z else 0)]
    rw [← hNext (Matrix.single x x 1)]
    simp only [trEn, Matrix.of_apply]
    rw [Finset.sum_filter, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [Complex.re_sum]
    · simp
  rw [← hid]
  exact hP4

lemma hdist_self {q : Type} [DecidableEq q] {m : ℕ} (x : Fin m → q) : hdist x x = 0 := by
  simp [hdist]

lemma hdist_comm {q : Type} [DecidableEq q] {m : ℕ} (x y : Fin m → q) : hdist x y = hdist y x := by
  unfold hdist
  congr 1
  ext j
  simp [ne_comm]

lemma hdist_triangle {q : Type} [DecidableEq q] {m : ℕ} (x y z : Fin m → q) :
    hdist x z ≤ hdist x y + hdist y z := by
  unfold hdist
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h : x j = y j
  · right; exact ⟨Finset.mem_univ _, fun h' => hj.2 (h.trans h')⟩
  · left; exact ⟨Finset.mem_univ _, h⟩

lemma ball_card {q : Type} [Fintype q] [DecidableEq q] [Nonempty q] {m : ℕ} (x : Fin m → q)
    (ρ : ℕ) :
    (Finset.univ.filter (fun z : Fin m → q => hdist x z ≤ ρ)).card ≤
      2 ^ m * (Fintype.card q) ^ ρ := by
  classical
  have hsub : Finset.univ.filter (fun z : Fin m → q => hdist x z ≤ ρ) ⊆
      (Finset.univ.filter (fun F : Finset (Fin m) => F.card ≤ ρ)).biUnion
        (fun F => Fintype.piFinset (fun j => if j ∈ F then (Finset.univ : Finset q) else {x j})) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_biUnion]
    refine ⟨Finset.univ.filter (fun j => x j ≠ z j), ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hz.2⟩
    · rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : x j ≠ z j
      · rw [if_pos (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩)]
        exact Finset.mem_univ _
      · rw [if_neg (by rw [Finset.mem_filter]; tauto)]
        push Not at hj
        rw [Finset.mem_singleton]; exact hj.symm
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  have hF : ∀ F ∈ Finset.univ.filter (fun F : Finset (Fin m) => F.card ≤ ρ),
      (Fintype.piFinset (fun j => if j ∈ F then (Finset.univ : Finset q) else {x j})).card ≤
        (Fintype.card q) ^ ρ := by
    intro F hF
    rw [Finset.mem_filter] at hF
    rw [Fintype.card_piFinset]
    calc ∏ j, (if j ∈ F then (Finset.univ : Finset q) else {x j}).card
        = ∏ j, (if j ∈ F then Fintype.card q else 1) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = (Fintype.card q) ^ F.card := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 1
          simp
      _ ≤ (Fintype.card q) ^ ρ := Nat.pow_le_pow_right Fintype.card_pos hF.2
  refine (Finset.sum_le_sum hF).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  calc (Finset.univ.filter (fun F : Finset (Fin m) => F.card ≤ ρ)).card
      ≤ (Finset.univ : Finset (Finset (Fin m))).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp [Finset.card_univ, Fintype.card_finset]

/-- Gilbert–Varshamov: a code of minimum distance `≥ d` covering the space with radius `d - 1`. -/
lemma gv_exists {q : Type} [Fintype q] [DecidableEq q] [Nonempty q] (m d : ℕ) (hd : 1 ≤ d) :
    ∃ C : Finset (Fin m → q), C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hdist x y) ∧
      (Fintype.card q) ^ m ≤ C.card * (2 ^ m * (Fintype.card q) ^ (d - 1)) := by
  classical
  set P := (Finset.univ : Finset (Finset (Fin m → q))).filter
    (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hdist x y) with hP
  obtain ⟨z0⟩ : Nonempty (Fin m → q) := inferInstance
  have hP0 : ({z0} : Finset (Fin m → q)) ∈ P := by
    rw [hP, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  obtain ⟨C, hCP, hmax⟩ := Finset.exists_max_image P Finset.card ⟨_, hP0⟩
  rw [hP, Finset.mem_filter] at hCP
  have hcover : ∀ z, ∃ x ∈ C, hdist x z ≤ d - 1 := by
    intro z
    by_contra hc
    push Not at hc
    have hzC : z ∉ C := by
      intro hz
      have := hc z hz
      rw [hdist_self] at this
      omega
    have hins : insert z C ∈ P := by
      rw [hP, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · have := hc y hy; rw [hdist_comm]; omega
      · have := hc x hx; omega
      · exact hCP.2 x hx y hy hxy
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hzC] at this
    omega
  refine ⟨C, ?_, hCP.2, ?_⟩
  · have := hmax _ hP0
    rw [Finset.card_singleton] at this
    exact Finset.card_pos.mp (by omega)
  · have hsub : (Finset.univ : Finset (Fin m → q)) ⊆
        C.biUnion (fun x => Finset.univ.filter (fun z => hdist x z ≤ d - 1)) := by
      intro z _
      obtain ⟨x, hx, hxz⟩ := hcover z
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    refine h1.trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ x ∈ C, (Finset.univ.filter (fun z => hdist x z ≤ d - 1)).card
        ≤ ∑ x ∈ C, 2 ^ m * (Fintype.card q) ^ (d - 1) :=
          Finset.sum_le_sum fun x _ => ball_card x (d - 1)
      _ = C.card * (2 ^ m * (Fintype.card q) ^ (d - 1)) := by rw [Finset.sum_const, smul_eq_mul]

/-- The outer code at `m` blocks: distance `≥ 2 ⌊m/T⌋ + 1`. -/
noncomputable def outerC (q : Type) [Fintype q] [DecidableEq q] [Nonempty q] (T m : ℕ) :
    Finset (Fin m → q) :=
  Classical.choose (gv_exists (q := q) m (2 * (m / T) + 1) (by omega))

lemma outerC_spec (q : Type) [Fintype q] [DecidableEq q] [Nonempty q] (T m : ℕ) :
    (outerC q T m).Nonempty ∧
      (∀ x ∈ outerC q T m, ∀ y ∈ outerC q T m, x ≠ y → 2 * (m / T) + 1 ≤ hdist x y) ∧
      (Fintype.card q) ^ m ≤ (outerC q T m).card * (2 ^ m * (Fintype.card q) ^ (2 * (m / T))) := by
  have := Classical.choose_spec (gv_exists (q := q) m (2 * (m / T) + 1) (by omega))
  simpa [outerC] using this

/-- Bounded-distance decoder of the outer code. -/
noncomputable def decOuter {q : Type} [Fintype q] [DecidableEq q] [Nonempty q] (T m : ℕ)
    (y : Fin m → q) : outerC q T m :=
  if h : ∃ x ∈ outerC q T m, hdist x y ≤ m / T then ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else ⟨(outerC_spec q T m).1.choose, (outerC_spec q T m).1.choose_spec⟩

lemma decOuter_eq {q : Type} [Fintype q] [DecidableEq q] [Nonempty q] (T m : ℕ)
    (x : outerC q T m) (y : Fin m → q) (hxy : hdist x.1 y ≤ m / T) : decOuter T m y = x := by
  have h : ∃ x ∈ outerC q T m, hdist x y ≤ m / T := ⟨x.1, x.2, hxy⟩
  unfold decOuter
  rw [dif_pos h]
  apply Subtype.ext
  show Classical.choose h = x.1
  by_contra hne
  have h1 := (Classical.choose_spec h).2
  have h2 := (outerC_spec q T m).2.1 _ (Classical.choose_spec h).1 _ x.2 hne
  have h3 := hdist_triangle (Classical.choose h) y x.1
  rw [hdist_comm y x.1] at h3
  omega

lemma prep_single {q α : Type} [Fintype q] [DecidableEq q] (ρ : q → Matrix α α ℂ) (c : q) :
    prepMap ρ (Matrix.single c c 1) = ρ c := by
  unfold prepMap
  rw [Finset.sum_eq_single c (fun c' _ hc' => by simp [Matrix.single_apply, Ne.symm hc']) (by simp)]
  simp

lemma meas_diag {q β : Type} [Fintype q] [DecidableEq q] [Fintype β] (Dc : q → Matrix β β ℂ)
    (Y : Matrix β β ℂ) (c : q) : measMap Dc Y c c = (Dc c * Y).trace := by
  unfold measMap
  rw [Matrix.sum_apply, Finset.sum_eq_single c (fun c' _ hc' => by simp [Matrix.single_apply, hc'])
    (by simp)]
  simp

lemma meas_single_diag {q β : Type} [Fintype q] [DecidableEq q] [Fintype β] [DecidableEq β]
    (Dc : q → Matrix β β ℂ) (u u' : β) (c : q) :
    measMap Dc (Matrix.single u u' 1) c c = Dc c u' u := by
  rw [meas_diag, Matrix.trace_mul_single]
  simp

/-- The diagonal of the measured block output is a trace against the product POVM. -/
lemma post_identity {q β γ N : Type} [Fintype q] [DecidableEq q] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype N] [DecidableEq N] {m : ℕ} (Dc : q → Matrix β β ℂ)
    (e : N ≃ (Fin m → β) × γ) (Y : Matrix N N ℂ) (y : Fin m → q) :
    tensorPowMap (measMap Dc) m (WildeQIT.partialTraceRight (Y.submatrix e.symm e.symm)) y y =
      ((Matrix.kroneckerMap (· * ·) (piTensor (fun j => Dc (y j))) (1 : Matrix γ γ ℂ)).submatrix e e
        * Y).trace := by
  have hL : tensorPowMap (measMap Dc) m (WildeQIT.partialTraceRight (Y.submatrix e.symm e.symm)) y y
      = ∑ u : Fin m → β, ∑ u' : Fin m → β, ∑ w : γ,
          Y (e.symm (u, w)) (e.symm (u', w)) * piTensor (fun j => Dc (y j)) u' u := by
    unfold tensorPowMap
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, piTensor, Matrix.of_apply,
      meas_single_diag, WildeQIT.partialTraceRight, Matrix.submatrix_apply, Finset.sum_mul]
  have hR : ((Matrix.kroneckerMap (· * ·) (piTensor (fun j => Dc (y j))) (1 : Matrix γ γ ℂ)).submatrix e e
        * Y).trace = ∑ u : Fin m → β, ∑ w : γ, ∑ u' : Fin m → β,
          piTensor (fun j => Dc (y j)) u u' * Y (e.symm (u', w)) (e.symm (u, w)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single w]
    · simp [Matrix.kroneckerMap_apply]
    · intro w' _ hw'
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw')]
    · simp
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  ring

/-- A Kraus map sends a basis projector to a density operator. -/
lemma kraus_density {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (x : α) :
    WildeQIT.IsDensityOperator (f (Matrix.single x x 1)) := by
  refine ⟨?_, ?_⟩
  · rw [hK.1]
    refine Matrix.posSemidef_sum _ fun l _ => ?_
    have : K l * Matrix.single x x (1:ℂ) * (K l)ᴴ =
        (Matrix.of fun y (_ : Unit) => K l y x) * (Matrix.of fun y (_ : Unit) => K l y x)ᴴ := by
      ext y y'
      rw [mul_single_mul_apply']
      simp [Matrix.mul_apply]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  · rw [trace_kraus hK]
    exact Matrix.trace_single_eq_same x (1:ℂ)

lemma kraus_diag_nonneg {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (x : α) (y : β) :
    0 ≤ (f (Matrix.single x x 1) y y).re := by
  rw [hK.1, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun l _ => ?_
  rw [mul_single_mul_apply']
  rw [Complex.mul_re]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (K l y x).re, sq_nonneg (K l y x).im]

lemma kraus_trace_single {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype ι]
    {f : SupOp α β} {K : ι → Matrix β α ℂ} (hK : IsKraus f K) (x : α) :
    ∑ y, f (Matrix.single x x 1) y y = 1 := by
  have := trace_kraus hK (Matrix.single x x (1:ℂ))
  rw [Matrix.trace_single_eq_same] at this
  exact this

section Code

variable {k : ℕ} (C0 : ClassicalCode a b k) (T : ℕ) (φ : a → ℂ) (n : ℕ)

/-- Encoding state of the concatenated code for the outer codeword `x`. -/
noncomputable def encN (x : Fin (n / k) → C0.Msg) : Matrix (Fin n → a) (Fin n → a) ℂ :=
  (Matrix.kroneckerMap (· * ·) (tensorPowMap (prepMap C0.enc) (n / k) (Matrix.single x x 1))
    (tensorPow (n % k) (ketBra φ φ))).submatrix (blockEquiv (Nat.div_add_mod' n k).symm a)
    (blockEquiv (Nat.div_add_mod' n k).symm a)

/-- Product POVM element of the inner decoders for the inner outcome string `y`. -/
noncomputable def LamN (y : Fin (n / k) → C0.Msg) : Matrix (Fin n → b) (Fin n → b) ℂ :=
  (Matrix.kroneckerMap (· * ·) (piTensor (fun j => C0.dec (y j)))
    (1 : Matrix (Fin (n % k) → b) (Fin (n % k) → b) ℂ)).submatrix
    (blockEquiv (Nat.div_add_mod' n k).symm b) (blockEquiv (Nat.div_add_mod' n k).symm b)

lemma lam_psd (y : Fin (n / k) → C0.Msg) : (LamN C0 n y).PosSemidef := by
  choose R hR using fun c => psd_factor (C0.dec c) (C0.dec_psd c)
  have h1 : piTensor (fun j => C0.dec (y j)) =
      piTensor (fun j => R (y j)) * (piTensor (fun j => R (y j)))ᴴ := by
    rw [piTensor_conjTranspose', piTensor_mul']
    congr 1; funext j; exact hR (y j)
  have h2 : Matrix.kroneckerMap (· * ·) (piTensor (fun j => C0.dec (y j)))
      (1 : Matrix (Fin (n % k) → b) (Fin (n % k) → b) ℂ) =
      (Matrix.kroneckerMap (· * ·) (piTensor (fun j => R (y j)))
        (1 : Matrix (Fin (n % k) → b) (Fin (n % k) → b) ℂ)) *
      (Matrix.kroneckerMap (· * ·) (piTensor (fun j => R (y j)))
        (1 : Matrix (Fin (n % k) → b) (Fin (n % k) → b) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← h1,
      Matrix.conjTranspose_one, Matrix.mul_one]
  unfold LamN
  rw [h2]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).submatrix _

lemma lam_sum : ∑ y : Fin (n / k) → C0.Msg, LamN C0 n y = 1 := by
  unfold LamN
  rw [← submatrix_sum']
  have : ∑ y : Fin (n / k) → C0.Msg, Matrix.kroneckerMap (· * ·) (piTensor (fun j => C0.dec (y j)))
      (1 : Matrix (Fin (n % k) → b) (Fin (n % k) → b) ℂ) =
      Matrix.kroneckerMap (· * ·) (∑ y : Fin (n / k) → C0.Msg, piTensor (fun j => C0.dec (y j)))
      (1 : Matrix (Fin (n % k) → b) (Fin (n % k) → b) ℂ) := by
    ext p p'
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [this, piTensor_sum' (fun _ c => C0.dec c), C0.dec_sum, piTensor_one',
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The concatenated classical code at blocklength `n`. -/
noncomputable def bigCode (hφ : IsUnitVec φ) : ClassicalCode a b n where
  Msg := outerC C0.Msg T (n / k)
  instNonempty := ⟨⟨_, (outerC_spec C0.Msg T (n / k)).1.choose_spec⟩⟩
  enc := fun x => encN C0 φ n x.1
  enc_density := by
    intro x
    obtain ⟨ιE, _, KE, hKE⟩ := isKraus_prep C0.enc C0.enc_density
    have h1 := isKraus_tensorPowMap hKE (n / k)
    have h2 := isKraus_kron (α := Fin (n / k) → Fin k → a)
      (fun xp : Fin (n % k) → a => ∏ j, φ (xp j)) (unit_prod (n % k) φ hφ)
    have h3 := isKraus_submatrix (blockEquiv (Nat.div_add_mod' n k).symm a)
    have := kraus_density (isKraus_comp (isKraus_comp h1 h2) h3) x.1
    unfold encN
    rw [tensorPow_ketBra]
    exact this
  dec := fun x => ∑ y ∈ Finset.univ.filter (fun y => decOuter T (n / k) y = x), LamN C0 n y
  dec_psd := fun x => Matrix.posSemidef_sum _ fun y _ => lam_psd C0 n y
  dec_sum := by
    rw [Finset.sum_fiberwise Finset.univ (decOuter T (n / k)) (fun y => LamN C0 n y)]
    exact lam_sum C0 n

end Code

section Err

variable {k : ℕ} (C0 : ClassicalCode a b k) (T : ℕ) (φ : a → ℂ) (hφ : IsUnitVec φ) (n : ℕ)

lemma block_diag (N : SupOp (Fin n → a) (Fin n → b)) (x y : Fin (n / k) → C0.Msg) :
    blockChannel (Nat.div_add_mod' n k).symm (prepMap C0.enc) (measMap C0.dec) N φ
        (Matrix.single x x 1) y y = (LamN C0 n y * N (encN C0 φ n x)).trace := by
  unfold blockChannel
  exact post_identity C0.dec (blockEquiv (Nat.div_add_mod' n k).symm b) (N (encN C0 φ n x)) y

lemma err_bounds (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsCPTP N)
    (x : outerC C0.Msg T (n / k)) :
    0 ≤ 1 - ((bigCode C0 T φ n hφ).dec x * N ((bigCode C0 T φ n hφ).enc x)).trace.re ∧
    1 - ((bigCode C0 T φ n hφ).dec x * N ((bigCode C0 T φ n hφ).enc x)).trace.re ≤
      ∑ y ∈ Finset.univ.filter (fun y => n / k / T < hdist x.1 y),
        (blockChannel (Nat.div_add_mod' n k).symm (prepMap C0.enc) (measMap C0.dec) N φ
          (Matrix.single x.1 x.1 1) y y).re := by
  obtain ⟨ιE, _, KE, hKE⟩ := isKraus_prep C0.enc C0.enc_density
  obtain ⟨ιD, _, KD, hKD⟩ := isKraus_meas C0.dec C0.dec_psd C0.dec_sum
  obtain ⟨ιN, _, KN, hKN⟩ := isKraus_of_isCPTP hN
  obtain ⟨ιM, _, KM, hKM⟩ := isKraus_block (Nat.div_add_mod' n k).symm hKE hKD hKN φ hφ
  set M := blockChannel (Nat.div_add_mod' n k).symm (prepMap C0.enc) (measMap C0.dec) N φ
    with hMdef
  have hdec : ((bigCode C0 T φ n hφ).dec x * N ((bigCode C0 T φ n hφ).enc x)).trace =
      ∑ y ∈ Finset.univ.filter (fun y => decOuter T (n / k) y = x),
        M (Matrix.single x.1 x.1 1) y y := by
    show ((∑ y ∈ Finset.univ.filter (fun y => decOuter T (n / k) y = x), LamN C0 n y) *
      N (encN C0 φ n x.1)).trace = _
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hMdef, block_diag]
  have htot := kraus_trace_single hKM x.1
  have hnn := fun y => kraus_diag_nonneg hKM x.1 y
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y => decOuter T (n / k) y = x) (fun y => M (Matrix.single x.1 x.1 1) y y)
  rw [htot] at hsplit
  have hre : 1 - (∑ y ∈ Finset.univ.filter (fun y => decOuter T (n / k) y = x),
      M (Matrix.single x.1 x.1 1) y y).re =
      (∑ y ∈ Finset.univ.filter (fun y => ¬ decOuter T (n / k) y = x),
        M (Matrix.single x.1 x.1 1) y y).re := by
    have := congrArg Complex.re hsplit
    rw [Complex.add_re, Complex.one_re] at this
    linarith
  rw [hdec, hre, Complex.re_sum]
  refine ⟨Finset.sum_nonneg fun y _ => hnn y, ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hle
    push Not at hle
    exact hy.2 (decOuter_eq T (n / k) x y hle)
  · intro y _ _; exact hnn y

lemma errMax_nonneg (N : SupOp (Fin n → a) (Fin n → b)) (hN : IsCPTP N) :
    0 ≤ errMax (bigCode C0 T φ n hφ) N := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (bigCode C0 T φ n hφ).Msg)
  have h2 : 1 - ((bigCode C0 T φ n hφ).dec x * N ((bigCode C0 T φ n hφ).enc x)).trace.re ≤
      errMax (bigCode C0 T φ n hφ) N := by
    unfold errMax
    exact Finset.le_sup' (fun m => 1 - (Matrix.trace ((bigCode C0 T φ n hφ).dec m *
      N ((bigCode C0 T φ n hφ).enc m))).re) (Finset.mem_univ x)
  exact le_trans (err_bounds C0 T φ hφ n N hN x).1 h2

lemma errMax_le [Nonempty a] [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) (hk : 0 < k)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hC0 : errMax C0 (tensorPowMap Φ k) ≤ η)
    {E : Type} [Fintype E] [DecidableEq E] (V : Matrix (C0.Msg × E) C0.Msg ℂ)
    (hV : IsMinimalStinespring (fun X => measMap C0.dec (tensorPowMap Φ k (prepMap C0.enc X))) V)
    (N : SupOp (Fin n → a) (Fin n → b)) (r : ℕ) (hN : IsChoiAlmostIID n r Φ N)
    (hm : 1 ≤ n / k) (hrt : r ≤ n / k / T) :
    errMax (bigCode C0 T φ n hφ) N ≤ 2 ^ (n / k) * ((n / k).choose r : ℝ) *
      (Fintype.card (C0.Msg × E) : ℝ) ^ r * η ^ (n / k / T - r + 1) := by
  obtain ⟨ιE, _, KE, hKE⟩ := isKraus_prep C0.enc C0.enc_density
  obtain ⟨ιD, _, KD, hKD⟩ := isKraus_meas C0.dec C0.dec_psd C0.dec_sum
  obtain ⟨ιP, _, KP, hKP⟩ := isKraus_of_isCPTP hΦ
  have hΛ : IsCPTP (fun X => measMap C0.dec (tensorPowMap Φ k (prepMap C0.enc X))) :=
    isCPTP_of_isKraus (isKraus_comp (isKraus_comp hKE (isKraus_tensorPowMap hKP k)) hKD)
  have hM := lemma_3 Φ hΦ k (prepMap C0.enc) (isCPTP_of_isKraus hKE) (measMap C0.dec)
    (isCPTP_of_isKraus hKD) n (n / k) (n % k) r hm (Nat.mod_lt n hk) (Nat.div_add_mod' n k).symm
    (le_trans hrt (Nat.div_le_self _ _)) N hN φ hφ
  have hΛη : ∀ c, 1 - η ≤ ((fun X => measMap C0.dec (tensorPowMap Φ k (prepMap C0.enc X)))
      (Matrix.single c c 1) c c).re := by
    intro c
    have h1 : errMax C0 (tensorPowMap Φ k) ≥
        1 - (Matrix.trace (C0.dec c * tensorPowMap Φ k (C0.enc c))).re :=
      Finset.le_sup' (fun m => 1 - (Matrix.trace (C0.dec m * tensorPowMap Φ k (C0.enc m))).re)
        (Finset.mem_univ c)
    show 1 - η ≤ (measMap C0.dec (tensorPowMap Φ k (prepMap C0.enc (Matrix.single c c 1))) c c).re
    rw [prep_single, meas_diag]
    linarith
  refine Finset.sup'_le _ _ fun x _ => ?_
  refine le_trans (err_bounds C0 T φ hφ n N hN.1 x).2 ?_
  exact tail_bound _ hΛ V hV (n / k) r (n / k / T) hm hrt (Nat.div_le_self _ _) _ hM η hη0 hη1
    hΛη x.1

end Err

/-- Rate of the concatenated code. -/
lemma rate_bound (q : Type) [Fintype q] [DecidableEq q] [Nonempty q] (T k : ℕ) (hk : 0 < k)
    (hT : 2 ≤ T) (R δ0 : ℝ) (hδ0 : 0 < δ0) (hR4 : 0 ≤ R - 4 * δ0)
    (hinner : R - δ0 ≤ Real.logb 2 (Fintype.card q) / k) (hRT : 2 * R ≤ T * δ0)
    (hkδ : 1 ≤ k * δ0) (n : ℕ) (hm : (R - 4 * δ0) / δ0 ≤ ((n / k : ℕ) : ℝ)) (hn : 0 < n) :
    R - 4 * δ0 ≤ Real.logb 2 ((outerC q T (n / k)).card) / n := by
  obtain ⟨hne, -, hgv⟩ := outerC_spec q T (n / k)
  have hL1 : (1:ℝ) ≤ Fintype.card q := by exact_mod_cast Fintype.card_pos
  have hCm : (0:ℝ) < (outerC q T (n / k)).card := by exact_mod_cast hne.card_pos
  have hgvR : ((Fintype.card q : ℕ) : ℝ) ^ (n / k) ≤ ((outerC q T (n / k)).card : ℝ) *
      (2 ^ (n / k) * ((Fintype.card q : ℕ) : ℝ) ^ (2 * (n / k / T))) := by exact_mod_cast hgv
  set lL := Real.logb 2 (Fintype.card q) with hlL
  set u : ℝ := ((n / k : ℕ) : ℝ) with hu
  set K : ℝ := (k : ℝ) with hK
  set τ : ℝ := (T : ℝ) with hτ
  have hlog : u * lL ≤ Real.logb 2 ((outerC q T (n / k)).card) + u +
      ((2 * (n / k / T) : ℕ) : ℝ) * lL := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hgvR
    rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h
    linarith
  have hlL0 : 0 ≤ lL := Real.logb_nonneg (by norm_num) hL1
  have hu0 : 0 ≤ u := by positivity
  have hK0 : 0 < K := by rw [hK]; exact_mod_cast hk
  have hτ2 : 2 ≤ τ := by rw [hτ]; exact_mod_cast hT
  have hτ0 : 0 < τ := by linarith
  have ht : (((n / k / T : ℕ)) : ℝ) ≤ u / τ := by
    rw [hu, hτ]; exact Nat.cast_div_le
  have h2t : ((2 * (n / k / T) : ℕ) : ℝ) * lL ≤ u * (2 * lL / τ) := by
    push_cast
    have := mul_le_mul_of_nonneg_right ht hlL0
    have e : u * (2 * lL / τ) = 2 * (u / τ * lL) := by field_simp
    rw [e]
    nlinarith
  have hA : u * (lL - 1 - 2 * lL / τ) ≤ Real.logb 2 ((outerC q T (n / k)).card) := by
    nlinarith
  have hinner' : K * (R - δ0) ≤ lL := by
    have := (le_div_iff₀ hK0).1 hinner
    linarith
  have hB : K * (R - 3 * δ0) ≤ lL - 1 - 2 * lL / τ := by
    have h1 : 0 ≤ 1 - 2 / τ := by
      rw [sub_nonneg, div_le_one hτ0]; exact hτ2
    have h2 : K * (R - δ0) * (1 - 2 / τ) ≤ lL * (1 - 2 / τ) :=
      mul_le_mul_of_nonneg_right hinner' h1
    have h3 : 2 * (R - δ0) / τ ≤ δ0 := by
      rw [div_le_iff₀ hτ0]; nlinarith
    have h4 : K * (2 * (R - δ0) / τ) ≤ K * δ0 := mul_le_mul_of_nonneg_left h3 hK0.le
    have e1 : lL * (1 - 2 / τ) = lL - 2 * lL / τ := by field_simp
    have e2 : K * (R - δ0) * (1 - 2 / τ) = K * (R - δ0) - K * (2 * (R - δ0) / τ) := by
      field_simp
    have hkδ' : 1 ≤ K * δ0 := hkδ
    nlinarith
  have hnle : (n : ℝ) ≤ (u + 1) * K := by
    have h1 : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk
    have h2 : (n : ℝ) < (k : ℝ) * ((n / k : ℕ) + 1) := by exact_mod_cast h1
    rw [hu, hK]; nlinarith
  have hmδ : R - 4 * δ0 ≤ u * δ0 := by
    have := (div_le_iff₀ hδ0).1 hm
    linarith
  have hC : (R - 4 * δ0) * n ≤ u * K * (R - 3 * δ0) := by
    have h1 : (R - 4 * δ0) * n ≤ (R - 4 * δ0) * ((u + 1) * K) :=
      mul_le_mul_of_nonneg_left hnle hR4
    have h2 : (R - 4 * δ0) * K ≤ u * δ0 * K := mul_le_mul_of_nonneg_right hmδ hK0.le
    nlinarith
  have hD : u * K * (R - 3 * δ0) ≤ u * (lL - 1 - 2 * lL / τ) := by
    have := mul_le_mul_of_nonneg_left hB hu0
    linarith
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  linarith

lemma pow_bound (m r T c1 X : ℕ) (h1 : T * r ≤ m) (h2 : (3 * T + c1) * r ≤ X) (h3 : 4 * X ≤ m) :
    (2:ℝ) ^ m * 2 ^ m * 2 ^ (c1 * r) * (1 / 8) ^ (m - T * r) ≤ (1 / 2) ^ X := by
  set u := m - T * r with hu
  have hmu : m = u + T * r := by omega
  have hP : (3 * T + c1) * r = 3 * (T * r) + c1 * r := by ring
  rw [hP] at h2
  have hexp : 2 * m + c1 * r + X ≤ 3 * u := by omega
  have e8 : ((1:ℝ) / 8) ^ u = ((1:ℝ) / 2) ^ (3 * u) := by
    rw [pow_mul]; norm_num
  rw [e8, ← pow_add, ← pow_add]
  have hX : ((1:ℝ) / 2) ^ (3 * u) = ((1:ℝ) / 2) ^ (m + m + c1 * r) * ((1:ℝ)/2) ^ X *
      ((1:ℝ)/2) ^ (3 * u - (m + m + c1 * r) - X) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hX]
  have h2pow : (2:ℝ) ^ (m + m + c1 * r) * ((1:ℝ) / 2) ^ (m + m + c1 * r) = 1 := by
    rw [← mul_pow]; norm_num
  have hle : ((1:ℝ)/2) ^ (3 * u - (m + m + c1 * r) - X) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : (0:ℝ) ≤ ((1:ℝ)/2) ^ X := by positivity
  calc (2:ℝ) ^ (m + m + c1 * r) * (((1:ℝ) / 2) ^ (m + m + c1 * r) * ((1:ℝ)/2) ^ X *
        ((1:ℝ)/2) ^ (3 * u - (m + m + c1 * r) - X))
      = ((2:ℝ) ^ (m + m + c1 * r) * ((1:ℝ) / 2) ^ (m + m + c1 * r)) * (((1:ℝ)/2) ^ X *
        ((1:ℝ)/2) ^ (3 * u - (m + m + c1 * r) - X)) := by ring
    _ = ((1:ℝ)/2) ^ X * ((1:ℝ)/2) ^ (3 * u - (m + m + c1 * r) - X) := by rw [h2pow, one_mul]
    _ ≤ ((1:ℝ)/2) ^ X * 1 := mul_le_mul_of_nonneg_left hle hpos
    _ = ((1:ℝ)/2) ^ X := mul_one _

lemma err_tendsto [Nonempty a] [Nonempty b] {k : ℕ} (C0 : ClassicalCode a b k) (T : ℕ)
    (hT : 1 ≤ T) (φ : a → ℂ) (hφ : IsUnitVec φ) (Φ : SupOp a b) (hΦ : IsCPTP Φ) (hk : 0 < k)
    (hC0 : errMax C0 (tensorPowMap Φ k) ≤ (1 / 8 : ℝ) ^ T)
    (N : ChannelSeq a b) (hN : N ∈ choiClass Φ) :
    Tendsto (fun n => errMax (bigCode C0 T φ n hφ) (N n)) atTop (𝓝 0) := by
  obtain ⟨hNch, r, hrn, hrlim, hNalm⟩ := hN
  obtain ⟨ιE, _, KE, hKE⟩ := isKraus_prep C0.enc C0.enc_density
  obtain ⟨ιD, _, KD, hKD⟩ := isKraus_meas C0.dec C0.dec_psd C0.dec_sum
  obtain ⟨ιP, _, KP, hKP⟩ := isKraus_of_isCPTP hΦ
  have hΛ : IsCPTP (fun X => measMap C0.dec (tensorPowMap Φ k (prepMap C0.enc X))) :=
    isCPTP_of_isKraus (isKraus_comp (isKraus_comp hKE (isKraus_tensorPowMap hKP k)) hKD)
  obtain ⟨E, _, _, V, hV⟩ := exists_minimal_stinespring _ hΛ
  set d := Fintype.card (C0.Msg × E) with hddef
  set c1 := Nat.log 2 d + 1 with hc1
  have hd : d ≤ 2 ^ c1 := (Nat.lt_pow_succ_log_self (by norm_num) d).le
  set K0 := 4 * k * (3 * T + c1) with hK0def
  have hK0 : 0 < K0 := by positivity
  have hev : ∀ᶠ n in atTop, r n * K0 < n := by
    have hK0r : (0:ℝ) < K0 := by exact_mod_cast hK0
    have h := (tendsto_order.1 hrlim).2 (1 / (K0 : ℝ)) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hnpos] at hn
    have : (r n : ℝ) * K0 < n := by
      calc (r n : ℝ) * K0 < 1 / K0 * n * K0 := mul_lt_mul_of_pos_right hn hK0r
        _ = n := by field_simp
    exact_mod_cast this
  have hbound : ∀ᶠ n in atTop,
      errMax (bigCode C0 T φ n hφ) (N n) ≤ ((1:ℝ) / 2) ^ (n / (4 * k)) := by
    filter_upwards [hev, eventually_ge_atTop k, eventually_ge_atTop 1] with n hn hnk hn1
    have hm1 : 1 ≤ n / k := by rw [Nat.le_div_iff_mul_le hk]; omega
    have hX : (3 * T + c1) * r n ≤ n / (4 * k) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have e : (3 * T + c1) * r n * (4 * k) = r n * K0 := by rw [hK0def]; ring
      rw [e]; exact hn.le
    have h4X : 4 * (n / (4 * k)) ≤ n / k := by
      rw [Nat.le_div_iff_mul_le hk]
      calc 4 * (n / (4 * k)) * k = n / (4 * k) * (4 * k) := by ring
        _ ≤ n := Nat.div_mul_le_self n (4 * k)
    have hTr : T * r n ≤ n / k := by
      calc T * r n ≤ (3 * T + c1) * r n := Nat.mul_le_mul_right _ (by omega)
        _ ≤ n / (4 * k) := hX
        _ ≤ 4 * (n / (4 * k)) := by omega
        _ ≤ n / k := h4X
    have hrt : r n ≤ n / k / T := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [mul_comm]; exact hTr
    have hmain := errMax_le C0 T φ hφ n Φ hΦ hk ((1 / 8 : ℝ) ^ T) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) hC0 V hV (N n) (r n) (hNalm n hn1) hm1 hrt
    refine hmain.trans ?_
    have hch : (((n / k).choose (r n) : ℕ) : ℝ) ≤ 2 ^ (n / k) := by
      exact_mod_cast Nat.choose_le_two_pow (n / k) (r n)
    have hdr : (d : ℝ) ^ (r n) ≤ 2 ^ (c1 * r n) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
    have hη : ((1 / 8 : ℝ) ^ T) ^ (n / k / T - r n + 1) ≤ (1 / 8 : ℝ) ^ (n / k - T * r n) := by
      rw [← pow_mul]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      have h1 := Nat.lt_mul_div_succ (n / k) (by omega : 0 < T)
      have e : T * (n / k / T - r n + 1) + T * r n = T * (n / k / T + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      generalize T * (n / k / T - r n + 1) = A at e ⊢
      generalize T * r n = B at e ⊢
      generalize T * (n / k / T + 1) = Cc at e h1
      omega
    have hη0 : (0:ℝ) ≤ ((1 / 8 : ℝ) ^ T) ^ (n / k / T - r n + 1) := by positivity
    calc 2 ^ (n / k) * (((n / k).choose (r n) : ℕ) : ℝ) * (d : ℝ) ^ r n *
          ((1 / 8 : ℝ) ^ T) ^ (n / k / T - r n + 1)
        ≤ 2 ^ (n / k) * 2 ^ (n / k) * 2 ^ (c1 * r n) * (1 / 8 : ℝ) ^ (n / k - T * r n) := by
          gcongr
      _ ≤ (1 / 2) ^ (n / (4 * k)) := pow_bound (n / k) (r n) T c1 (n / (4 * k)) hTr hX h4X
  have hlim : Tendsto (fun n => ((1:ℝ) / 2) ^ (n / (4 * k))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Nat.tendsto_div_const_atTop (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hbound
  exact Filter.Eventually.of_forall fun n => errMax_nonneg C0 T φ hφ n (N n) (hNch n)

theorem univ_achievable [Nonempty a] [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) (R R' : ℝ)
    (hR : IsAchievableC (memoryless Φ) R) (hR'0 : 0 ≤ R') (hR'R : R' < R) :
    IsUnivAchievableC Φ R' := by
  obtain ⟨hR0, C, hCerr, hCrate⟩ := hR
  set δ0 := (R - R') / 4 with hδ0def
  have hδ0 : 0 < δ0 := by rw [hδ0def]; linarith
  have hR4 : R - 4 * δ0 = R' := by rw [hδ0def]; ring
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * R / δ0 + 2)
  have hT2 : 2 ≤ T := by
    have : (0:ℝ) ≤ 2 * R / δ0 := by positivity
    have : (2:ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hRT : 2 * R ≤ T * δ0 := by
    have h1 : 2 * R / δ0 ≤ T := by linarith
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hη0 : (0:ℝ) < (1 / 8) ^ T := by positivity
  have hev1 := (tendsto_order.1 hCerr).2 _ hη0
  have hev2 := hCrate δ0 hδ0
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    (hev1.and (hev2.and (eventually_ge_atTop (⌈1 / δ0⌉₊ + 1)))).exists
  have hkpos : 0 < k := by omega
  have hkδ : 1 ≤ (k : ℝ) * δ0 := by
    have h1 : (1 / δ0 : ℝ) ≤ ⌈1 / δ0⌉₊ := Nat.le_ceil _
    have h2 : ((⌈1 / δ0⌉₊ : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hk3
    have h3 : 1 / δ0 ≤ k := by linarith
    rw [div_le_iff₀ hδ0] at h3
    linarith
  obtain ⟨a0⟩ := (inferInstance : Nonempty a)
  set φ : a → ℂ := Pi.single a0 1 with hφdef
  have hφ : IsUnitVec φ := by
    simp only [IsUnitVec, dotProduct, hφdef, Pi.star_apply]
    rw [Finset.sum_eq_single a0 (fun x _ hx => by simp [Pi.single_apply, hx]) (by simp)]
    simp
  refine ⟨hR'0, fun n => bigCode (C k) T φ n hφ, ?_, ?_⟩
  · intro δ hδ
    filter_upwards [eventually_ge_atTop (k * (⌈R' / δ0⌉₊ + 1))] with n hn
    have hnk : ⌈R' / δ0⌉₊ + 1 ≤ n / k := by
      rw [Nat.le_div_iff_mul_le hkpos, mul_comm]; exact hn
    have hn0 : 0 < n := by
      have : 0 < k * (⌈R' / δ0⌉₊ + 1) := by positivity
      omega
    have hm : (R - 4 * δ0) / δ0 ≤ ((n / k : ℕ) : ℝ) := by
      rw [hR4]
      have h1 : R' / δ0 ≤ ⌈R' / δ0⌉₊ := Nat.le_ceil _
      have h2 : ((⌈R' / δ0⌉₊ + 1 : ℕ) : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hnk
      push_cast at h2
      linarith
    have hrate := rate_bound (C k).Msg T k hkpos hT2 R δ0 hδ0 (by rw [hR4]; exact hR'0) hk2 hRT
      hkδ n hm hn0
    rw [hR4] at hrate
    show R' - δ ≤ Real.logb 2 (Fintype.card (bigCode (C k) T φ n hφ).Msg) / n
    have hcard : Fintype.card (bigCode (C k) T φ n hφ).Msg = (outerC (C k).Msg T (n / k)).card :=
      Fintype.card_coe _
    rw [hcard]
    linarith
  · intro N hN
    exact err_tendsto (C k) T (by omega) φ hφ Φ hΦ hkpos hk1.le N hN

theorem capC_le [Nonempty a] [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) :
    capC (memoryless Φ) ≤ capCUniv Φ := by
  unfold capC
  refine iSup₂_le fun R hR => ?_
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hcR : c.toReal < R := ENNReal.toReal_lt_of_lt_ofReal hc
  have hctop : c ≠ ⊤ := ne_top_of_lt hc
  have hU := univ_achievable Φ hΦ R c.toReal hR ENNReal.toReal_nonneg hcR
  rw [← ENNReal.ofReal_toReal hctop]
  unfold capCUniv
  exact le_iSup₂_of_le (f := fun R (_ : IsUnivAchievableC Φ R) => ENNReal.ofReal R) c.toReal hU
    le_rfl

lemma memoryless_mem [Nonempty a] [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) :
    memoryless Φ ∈ choiClass Φ := by
  obtain ⟨ι, _, K, hK⟩ := isKraus_of_isCPTP hΦ
  refine ⟨fun n => isCPTP_of_isKraus (isKraus_tensorPowMap hK n), fun _ => 0,
    fun n => Nat.zero_le n, ?_, fun n hn => example_a Φ hΦ n hn⟩
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

end T1

/-- Theorem 1, Eq. (91), p. 19 (universal robustness of classical communication): for every
`Φ ∈ CPTP(A, B)`, `C_univ(𝔖_Φ) = inf_{N ∈ 𝔖_Φ} C(N) = C(Φ)`, where `C(Φ) = C({Φ^{⊗n}})` is the
operational classical capacity of the memoryless sequence (Definition 3). -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ) :
    capCUniv Φ = ⨅ N ∈ choiClass Φ, capC N ∧
    ⨅ N ∈ choiClass Φ, capC N = capC (memoryless Φ) := by
  have h1 : capCUniv Φ ≤ ⨅ N ∈ choiClass Φ, capC N := by
    refine le_iInf₂ fun N hN => ?_
    unfold capCUniv capC
    refine iSup₂_le fun R hR => ?_
    obtain ⟨h0, C, hrate, herr⟩ := hR
    exact le_iSup₂_of_le (f := fun R (_ : IsAchievableC N R) => ENNReal.ofReal R) R
      ⟨h0, C, herr N hN, hrate⟩ le_rfl
  have h2 : ⨅ N ∈ choiClass Φ, capC N ≤ capC (memoryless Φ) :=
    iInf₂_le _ (T1.memoryless_mem Φ hΦ)
  have h3 : capC (memoryless Φ) ≤ capCUniv Φ := T1.capC_le Φ hΦ
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm h2 (h3.trans h1)⟩
