-- Prove2me | solution 1 for MixedCloning.Optimal.rpc_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:44:09.699959+00:00
-- url     : https://prove2.me/submissions/dcf956b5-25f7-4e3e-bf49-5500284cd364

import Theorems.hex_10.hex_75.Thm_RandomDimReduction_Channel_lemma_5_4
import Theorems.hex_5c.hex_50.Thm_RandomDimReduction_Channel_lemma_5_5
import Theorems.hex_a2.hex_a0.Thm_RandomDimReduction_Channel_schur_coordinates_exist
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise



namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma integral_entry {X α β : Type} [MeasurableSpace X] [Fintype α] [Fintype β]
    (μ : Measure X) (f : X → Matrix α β ℂ)
    (hf : Integrable (fun x => (Matrix.of.symm (f x) : α → β → ℂ)) μ) (i : α) (j : β) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ := by
  have h1 : (∫ x, f x ∂μ) = ∫ x, (Matrix.of.symm (f x) : α → β → ℂ) ∂μ := rfl
  rw [h1]
  let L : (α → β → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => β → ℂ) i)
  exact (L.integral_comp_comm hf).symm

lemma integrable_of_continuous {G α β : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [Fintype α] [Fintype β]
    (μ : Measure G) [IsFiniteMeasure μ] (f : G → Matrix α β ℂ) (hf : Continuous f) :
    Integrable (fun x => (Matrix.of.symm (f x) : α → β → ℂ)) μ :=
  (show Continuous (fun x => (Matrix.of.symm (f x) : α → β → ℂ)) from hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma tensor_mul' {a b c : Type} [Fintype b] (n : ℕ)
    (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    tensor n (A * B) = tensor n A * tensor n B := by
  ext i j
  simp only [tensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun t z => A (i t) z * B z (j t)

lemma tensor_conjTranspose' {a b : Type} (n : ℕ) (A : Matrix a b ℂ) :
    tensor n Aᴴ = (tensor n A)ᴴ := by
  ext i j
  simp [tensor, Matrix.conjTranspose_apply]

lemma tensor_transpose' {a b : Type} (n : ℕ) (A : Matrix a b ℂ) :
    tensor n Aᵀ = (tensor n A)ᵀ := by
  ext i j
  rfl

lemma tensorPermutation_one' (n d : ℕ) : QAlgorithms.Schur.tensorPermutation d n 1 = 1 := by
  ext i j
  rfl

lemma baseEmbedding_isometry {r d : ℕ} (hrd : r ≤ d) :
    (baseEmbedding r d)ᴴ * baseEmbedding r d = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨a.val, lt_of_lt_of_le a.isLt hrd⟩ : Fin d)]
  · simp [Matrix.conjTranspose_apply, baseEmbedding, Matrix.one_apply, Fin.ext_iff]
  · intro i _ hi
    have : i.val ≠ a.val := fun h => hi (Fin.ext h)
    simp [Matrix.conjTranspose_apply, baseEmbedding, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma baseEmbedding_transpose (r d : ℕ) :
    (baseEmbedding r d)ᵀ = (baseEmbedding r d)ᴴ := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, baseEmbedding]
  split_ifs <;> simp

/-- Key structural identity: in Schur coordinates, `U_r (A^{⊗n})ᵀ U_d†` is block diagonal
with identity Specht part. -/
lemma key {n d r : ℕ} {κ : SpechtModel n} (hn : 0 < n) (hr : 1 ≤ r) (hrd : r ≤ d)
    (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (A : Matrix (Fin d) (Fin r) ℂ) :
    ∃ M : ∀ lam : Shape n, Matrix (Fin (weylDim r lam)) (Fin (weylDim d lam)) ℂ,
      Sr.U * (tensor n A)ᵀ * Sd.Uᴴ =
        Matrix.blockDiagonal' (fun lam =>
          Matrix.kronecker (1 : Op (Fin (spechtDim lam))) (M lam)) := by
  set W0 := baseEmbedding r d with hW0
  have hW : W0ᴴ * W0 = 1 := baseEmbedding_isometry hrd
  obtain ⟨eta, heta, -⟩ := lemma_5_5 n r d hn hr hrd κ Sd Sr W0 hW
  set B := A * W0ᴴ
  have hA : A = B * W0 := by
    rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have h2 := Sd.intertwines 1 Bᵀ
  rw [tensorPermutation_one', Matrix.mul_one] at h2
  have hk1 : ∀ lam, ((κ.action lam 1 : Matrix.unitaryGroup _ ℂ) : Op (Fin (spechtDim lam))) = 1 := by
    intro lam; rw [map_one]; rfl
  simp only [hk1] at h2
  refine ⟨fun lam => (eta lam)ᴴ * Sd.nu lam Bᵀ, ?_⟩
  -- tensor W0 = Sd.Uᴴ * BD1 * Sr.U
  have htW : tensor n W0 = Sd.Uᴴ * (Sd.U * tensor n W0 * Sr.Uᴴ) * Sr.U := by
    simp only [← Matrix.mul_assoc, Sd.right_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Sr.right_unitary, Matrix.mul_one]
  have htB : tensor n Bᵀ = Sd.Uᴴ * (Sd.U * tensor n Bᵀ * Sd.Uᴴ) * Sd.U := by
    simp only [← Matrix.mul_assoc, Sd.right_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Sd.right_unitary, Matrix.mul_one]
  rw [heta] at htW
  rw [h2] at htB
  have hT : (tensor n A)ᵀ = (tensor n W0)ᴴ * tensor n Bᵀ := by
    rw [← tensor_transpose', hA, Matrix.transpose_mul, tensor_mul', baseEmbedding_transpose,
      tensor_conjTranspose']
  rw [hT, htW, htB]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Sd.left_unitary, Matrix.mul_one, ← Matrix.mul_assoc Sd.U Sd.Uᴴ, Sd.left_unitary,
    Matrix.one_mul, ← Matrix.mul_assoc Sr.U, Sr.left_unitary, Matrix.one_mul]
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext lam
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

end RPCAux


namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

section BD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]

lemma bd_sum_right {γ : ι → Type} [∀ i, Fintype (γ i)] (B : ∀ i, Matrix (β i) (γ i) ℂ)
    (g : (Σ i, γ i) → ℂ) (l : ι) (u : β l) :
    ∑ y, Matrix.blockDiagonal' B ⟨l, u⟩ y * g y = ∑ v, B l u v * g ⟨l, v⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single l]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro v _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]
  · simp

lemma bd_mul_apply {γ : ι → Type} [∀ i, Fintype (γ i)] {δ : Type} (B : ∀ i, Matrix (β i) (γ i) ℂ)
    (N : Matrix (Σ i, γ i) δ ℂ) (l : ι) (u : β l) (x : δ) :
    (Matrix.blockDiagonal' B * N) ⟨l, u⟩ x = ∑ v, B l u v * N ⟨l, v⟩ x := by
  rw [Matrix.mul_apply]
  exact bd_sum_right B (fun y => N y x) l u

lemma sum_bd (B : ∀ i, Matrix (β i) (β i) ℂ) (f g : (Σ i, β i) → ℂ) :
    ∑ x, ∑ y, f x * Matrix.blockDiagonal' B x y * g y =
      ∑ l, ∑ u, ∑ v, f ⟨l, u⟩ * B l u v * g ⟨l, v⟩ := by
  have h : ∀ x, ∑ y, f x * Matrix.blockDiagonal' B x y * g y =
      f x * ∑ y, Matrix.blockDiagonal' B x y * g y := by
    intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
  simp only [h]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ => ?_
  rw [bd_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_; ring

end BD

section Words
variable {d r n : ℕ}

def fstW (o : Fin n → Fin d × Fin r) : Fin n → Fin d := fun t => (o t).1
def sndW (o : Fin n → Fin d × Fin r) : Fin n → Fin r := fun t => (o t).2
def joinW (i : Fin n → Fin d) (z : Fin n → Fin r) : Fin n → Fin d × Fin r := fun t => (i t, z t)

@[simp] lemma fstW_join (i : Fin n → Fin d) (z : Fin n → Fin r) : fstW (joinW i z) = i := rfl
@[simp] lemma sndW_join (i : Fin n → Fin d) (z : Fin n → Fin r) : sndW (joinW i z) = z := rfl

lemma sum_O (g : (Fin n → Fin d × Fin r) → ℂ) :
    ∑ o, g o = ∑ i, ∑ z, g (joinW i z) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin d) (fun _ => Fin r)) _ _
    (fun o => rfl)

/-- The amplitude matrix of a purification vector. -/
def Au (v : Fin d × Fin r → ℂ) : Matrix (Fin d) (Fin r) ℂ := fun i z => v (i, z)

/-- The rank-one block `T_{i,·} (T_{i',·})^†`. -/
def Ymat {α β : Type} (T : Matrix α β ℂ) (i i' : α) : Matrix β β ℂ :=
  fun z2 z3 => T i z2 * conj (T i' z3)

lemma aux_entry (U : Matrix.unitaryGroup (Fin r) ℂ) (o o2 : Fin n → Fin d × Fin r) :
    MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U) o o2 =
      if fstW o = fstW o2 then tensor n (U : Matrix (Fin r) (Fin r) ℂ) (sndW o) (sndW o2)
      else 0 := by
  unfold MixedCloning.Optimal.tensorPower MixedCloning.Optimal.auxAction
  split_ifs with h
  · simp only [tensor, sndW]
    refine Finset.prod_congr rfl fun t _ => ?_
    have : (o t).1 = (o2 t).1 := congrFun h t
    simp [this]
  · obtain ⟨t, ht⟩ : ∃ t, (o t).1 ≠ (o2 t).1 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma pure_entry (v : Fin d × Fin r → ℂ) (i2 i3 : Fin n → Fin d) (z2 z3 : Fin n → Fin r) :
    MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v) (joinW i2 z2) (joinW i3 z3)
      = tensor n (Au v) i2 z2 * conj (tensor n (Au v) i3 z3) := by
  simp [MixedCloning.Optimal.tensorPower, MixedCloning.Optimal.pure, tensor, Au, joinW,
    Finset.prod_mul_distrib, map_prod]

lemma sum_aux (U : Matrix.unitaryGroup (Fin r) ℂ) (o : Fin n → Fin d × Fin r)
    (g : (Fin n → Fin d × Fin r) → ℂ) :
    ∑ o2, MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U) o o2
        * g o2 =
      ∑ z2, tensor n (U : Matrix (Fin r) (Fin r) ℂ) (sndW o) z2 * g (joinW (fstW o) z2) := by
  rw [sum_O, Finset.sum_eq_single (fstW o)]
  · simp [aux_entry]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro z _
    rw [aux_entry, if_neg (by simpa using Ne.symm hi), zero_mul]
  · simp

lemma integrand_entry (U : Matrix.unitaryGroup (Fin r) ℂ) (v : Fin d × Fin r → ℂ)
    (o o' : Fin n → Fin d × Fin r) :
    (let A := MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U);
      A * MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v) * Aᴴ) o o' =
    (tensor n (U : Matrix (Fin r) (Fin r) ℂ) * Ymat (tensor n (Au v)) (fstW o) (fstW o') *
      (tensor n (U : Matrix (Fin r) (Fin r) ℂ))ᴴ) (sndW o) (sndW o') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ∀ o3 : Fin n → Fin d × Fin r,
      (∑ o2, MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U) o o2
        * MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v) o2 o3) =
      ∑ z2, tensor n (U : Matrix (Fin r) (Fin r) ℂ) (sndW o) z2 *
        MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v)
          (joinW (fstW o) z2) o3 := fun o3 => sum_aux U o _
  simp only [h1]
  have h2 := sum_aux (d := d) U o' (fun o3 => star (∑ z2, tensor n (U : Matrix (Fin r) (Fin r) ℂ)
      (sndW o) z2 * MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v)
          (joinW (fstW o) z2) o3))
  have h3 : ∑ o3, (∑ z2, tensor n (U : Matrix (Fin r) (Fin r) ℂ) (sndW o) z2 *
        MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v)
          (joinW (fstW o) z2) o3) *
      star (MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U) o' o3)
      = star (∑ o3, MixedCloning.Optimal.tensorPower n
          (MixedCloning.Optimal.auxAction (d := d) U) o' o3 *
        star (∑ z2, tensor n (U : Matrix (Fin r) (Fin r) ℂ) (sndW o) z2 *
          MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v)
            (joinW (fstW o) z2) o3)) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun o3 _ => ?_
    rw [star_mul, star_star, mul_comm]
  rw [h3, h2, star_sum]
  refine Finset.sum_congr rfl fun z3 _ => ?_
  rw [star_mul, star_star]
  congr 1
  refine Finset.sum_congr rfl fun z2 _ => ?_
  rw [pure_entry]
  simp [Ymat]

end Words

end RPCAux


namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {d r n : ℕ}

lemma cont_tensorU (n r : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ => tensor n (U : Matrix (Fin r) (Fin r) ℂ)) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetProd _ fun t _ => continuous_subtype_val.matrix_elem (i t) (j t)

lemma cont_aux (d n r : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin r) ℂ =>
      MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U)) := by
  apply continuous_matrix
  intro o o2
  refine continuous_finsetProd _ fun t _ => ?_
  by_cases h : (o t).1 = (o2 t).1
  · simp only [MixedCloning.Optimal.auxAction, h, if_true]
    exact continuous_subtype_val.matrix_elem _ _
  · simp only [MixedCloning.Optimal.auxAction, h, if_false]
    exact continuous_const

lemma F_entry (v : Fin d × Fin r → ℂ) (o o' : Fin n → Fin d × Fin r) :
    (∫ U, (let A := MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U);
      A * MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v) * Aᴴ)
        ∂MixedCloning.Optimal.haar r) o o' =
      twirl n r (Ymat (tensor n (Au v)) (fstW o) (fstW o')) (sndW o) (sndW o') := by
  unfold twirl
  have c1 := cont_aux d n r
  have c2 := cont_tensorU n r
  rw [integral_entry _ _ (integrable_of_continuous _ _
      ((c1.matrix_mul continuous_const).matrix_mul c1.matrix_conjTranspose)),
    integral_entry _ _ (integrable_of_continuous _ _
      ((c2.matrix_mul continuous_const).matrix_mul c2.matrix_conjTranspose))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact integrand_entry U v o o'

lemma twirl_conj (hn : 0 < n) (hr : 1 ≤ r) {κ : SpechtModel n} (Sr : SchurTransform κ r)
    (X : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) :
    twirl n r X = Sr.Uᴴ * twirlBlocks Sr X * Sr.U := by
  rw [← lemma_5_4 n r hn hr κ Sr X]
  simp only [← Matrix.mul_assoc, Sr.right_unitary, Matrix.one_mul]
  rw [Matrix.mul_assoc, Sr.right_unitary, Matrix.mul_one]

lemma ymat_conj {κ : SpechtModel n} (Sr : SchurTransform κ r)
    (T : Matrix (Fin n → Fin d) (Fin n → Fin r) ℂ) (i i' : Fin n → Fin d) (x y : SchurIndex n r) :
    (Sr.U * Ymat T i i' * Sr.Uᴴ) x y = (Sr.U * Tᵀ) x i * conj ((Sr.U * Tᵀ) y i') := by
  simp only [Matrix.mul_apply, Ymat, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Entry formula for `U_r^† B U_r` with `B` block diagonal with blocks `P ⊗ c•1`. -/
lemma twirl_entry {κ : SpechtModel n} (Sr : SchurTransform κ r)
    (X : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) (z z' : Fin n → Fin r) :
    (Sr.Uᴴ * twirlBlocks Sr X * Sr.U) z z' =
      ∑ lam : Shape n, ∑ p : Fin (spechtDim lam), ∑ b : Fin (weylDim r lam),
        ∑ p' : Fin (spechtDim lam),
          conj (Sr.U ⟨lam, (p, b)⟩ z) *
            ((∑ c, (Sr.U * X * Sr.Uᴴ) ⟨lam, (p, c)⟩ ⟨lam, (p', c)⟩) * (weylDim r lam : ℂ)⁻¹) *
            Sr.U ⟨lam, (p', b)⟩ z' := by
  have h : (Sr.Uᴴ * twirlBlocks Sr X * Sr.U) z z' =
      ∑ x, ∑ y, Sr.Uᴴ z x * twirlBlocks Sr X x y * Sr.U y z' := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h]
  unfold twirlBlocks
  rw [sum_bd (f := fun x => Sr.Uᴴ z x) (g := fun y => Sr.U y z')]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun p' _ => Finset.sum_eq_single b ?_ ?_]
  · refine Finset.sum_congr rfl fun p' _ => ?_
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      WildeQIT.partialTraceRight, schurBlock, RCLike.star_def]
  · intro b' _ hb
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Ne.symm hb]
  · simp

end RPCAux


namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {d r n : ℕ} {κ : SpechtModel n}

lemma rows_orth {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (U : Matrix α β ℂ)
    (h : U * Uᴴ = 1) (y y' : α) :
    ∑ i, U y i * conj (U y' i) = if y = y' then 1 else 0 := by
  have := congrFun (congrFun h y) y'
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this

/-- Entrywise complex conjugate of the Schur transform. -/
def Vm (Sd : SchurTransform κ d) : Matrix (SchurIndex n d) (Fin n → Fin d) ℂ :=
  fun y x => conj (Sd.U y x)

lemma Vm_iso (Sd : SchurTransform κ d) : (Vm Sd)ᴴ * Vm Sd = 1 := by
  have h := Sd.right_unitary
  ext x x'
  have hx := congrArg (fun M => conj (M x x')) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vm, RCLike.star_def, map_sum,
    map_mul] at hx ⊢
  rw [hx, Matrix.one_apply]
  split_ifs <;> simp

/-- Normalising constant `(S_λ D_λ)^{-1/2}`. -/
def cc (r : ℕ) (lam : Shape n) : ℂ :=
  (((Real.sqrt ((spechtDim lam : ℝ) * (weylDim r lam : ℝ)))⁻¹ : ℝ) : ℂ)

lemma cc_conj (lam : Shape n) : conj (cc r lam) = cc r lam := by
  simp [cc]

lemma cc_sq (lam : Shape n) :
    cc r lam * cc r lam = (((spechtDim lam : ℝ) * (weylDim r lam : ℝ))⁻¹ : ℝ) := by
  unfold cc
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

def alpha (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (w : SchurIndex n r) :
    Matrix (Fin n → Fin d × Fin r) (Fin (spechtDim w.1) × Fin (weylDim d w.1)) ℂ :=
  fun o pa => cc r w.1 * (Sd.U ⟨w.1, pa⟩ (fstW o) * conj (Sr.U ⟨w.1, (pa.1, w.2.2)⟩ (sndW o)))

def beta (Sd : SchurTransform κ d) (w : SchurIndex n r) :
    Matrix (Fin (spechtDim w.1) × Fin (weylDim d w.1)) (Fin n → Fin d) ℂ :=
  fun pa x => Vm Sd ⟨w.1, (w.2.1, pa.2)⟩ x

def KE (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (w : SchurIndex n r) :
    Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d) ℂ := alpha Sd Sr w * beta Sd w

def KE' (Sd : SchurTransform κ d) (o0 : Fin n → Fin d × Fin r) (y : SchurIndex n d) :
    Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d) ℂ :=
  fun o x => (if weylDim r y.1 = 0 ∧ o = o0 then 1 else 0) * Vm Sd y x

lemma alpha_iso (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (w : SchurIndex n r) :
    (alpha Sd Sr w)ᴴ * alpha Sd Sr w = (cc r w.1 * cc r w.1) • (1 : Matrix _ _ ℂ) := by
  ext pa pa'
  rw [Matrix.mul_apply, sum_O]
  have hterm : ∀ (i : Fin n → Fin d) (z : Fin n → Fin r),
      (alpha Sd Sr w)ᴴ pa (joinW i z) * alpha Sd Sr w (joinW i z) pa' =
        (cc r w.1 * cc r w.1) * (Sd.U ⟨w.1, pa'⟩ i * conj (Sd.U ⟨w.1, pa⟩ i)) *
          (Sr.U ⟨w.1, (pa.1, w.2.2)⟩ z * conj (Sr.U ⟨w.1, (pa'.1, w.2.2)⟩ z)) := by
    intro i z
    simp only [Matrix.conjTranspose_apply, alpha, RCLike.star_def, map_mul, cc_conj,
      Complex.conj_conj, fstW_join, sndW_join]
    ring
  simp only [hterm]
  have hsplit : ∀ (c : ℂ) (f : (Fin n → Fin d) → ℂ) (g : (Fin n → Fin r) → ℂ),
      ∑ i, ∑ z, c * f i * g z = c * (∑ i, f i) * (∑ z, g z) := by
    intro c f g
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hsplit, rows_orth _ Sd.left_unitary, rows_orth _ Sr.left_unitary]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : pa = pa'
  · subst h; simp
  · have h1 : ¬ (⟨w.1, pa'⟩ : SchurIndex n d) = ⟨w.1, pa⟩ := by
      intro e; exact h (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
    rw [if_neg h1, if_neg h]; ring

lemma KE_norm (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (w : SchurIndex n r) :
    (KE Sd Sr w)ᴴ * KE Sd Sr w = (cc r w.1 * cc r w.1) • ((beta Sd w)ᴴ * beta Sd w) := by
  unfold KE
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (alpha Sd Sr w)ᴴ,
    alpha_iso, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

lemma beta_entry (Sd : SchurTransform κ d) (w : SchurIndex n r) (x x' : Fin n → Fin d) :
    ((beta Sd w)ᴴ * beta Sd w) x x' = (spechtDim w.1 : ℂ) *
      ∑ a, conj (Vm Sd ⟨w.1, (w.2.1, a)⟩ x) * Vm Sd ⟨w.1, (w.2.1, a)⟩ x' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [beta, Matrix.conjTranspose_apply, RCLike.star_def]

lemma KE'_norm (Sd : SchurTransform κ d) (o0 : Fin n → Fin d × Fin r) (y : SchurIndex n d)
    (x x' : Fin n → Fin d) :
    ((KE' (r := r) Sd o0 y)ᴴ * KE' Sd o0 y) x x' =
      (if weylDim r y.1 = 0 then 1 else 0) * (conj (Vm Sd y x) * Vm Sd y x') := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, KE', RCLike.star_def, map_mul]
  by_cases h : weylDim r y.1 = 0
  · simp [h]
  · simp [h]

lemma cc_factor (lam : Shape n) (hS : 0 < spechtDim lam) (hD : weylDim r lam ≠ 0) :
    (weylDim r lam : ℂ) * (cc r lam * cc r lam * (spechtDim lam : ℂ)) = 1 := by
  rw [cc_sq]
  have h1 : (spechtDim lam : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have h2 : (weylDim r lam : ℝ) ≠ 0 := by exact_mod_cast hD
  push_cast
  field_simp

lemma aux_sum {D A : ℕ} (c S : ℂ) (f : Fin A → ℂ) (h : D ≠ 0 → (D : ℂ) * (c * S) = 1) :
    ∑ _b : Fin D, c * (S * ∑ a, f a) + ∑ a, (if D = 0 then 1 else 0) * f a = ∑ a, f a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hD : D = 0
  · subst hD; simp
  · simp only [hD, if_false, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (D : ℂ), h hD, one_mul]

def KF (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (o0 : Fin n → Fin d × Fin r) :
    SchurIndex n r ⊕ SchurIndex n d → Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d) ℂ :=
  Sum.elim (KE Sd Sr) (KE' Sd o0)

lemma KF_norm (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (o0 : Fin n → Fin d × Fin r) :
    ∑ j, (KF Sd Sr o0 j)ᴴ * KF Sd Sr o0 j = 1 := by
  ext x x'
  rw [← Vm_iso Sd, Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [KF, Sum.elim_inl, Sum.elim_inr, KE_norm, Matrix.smul_apply, smul_eq_mul,
    beta_entry, KE'_norm]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have hS : 0 < spechtDim lam := Fin.pos s
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  refine aux_sum (cc r lam * cc r lam) (spechtDim lam : ℂ)
    (fun a => conj (Vm Sd ⟨lam, (s, a)⟩ x) * Vm Sd ⟨lam, (s, a)⟩ x') ?_
  intro hD
  rw [cc_factor lam hS hD]

end RPCAux


namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {d r n : ℕ} {κ : SpechtModel n}

lemma Q_entry (Sd : SchurTransform κ d) (Sr : SchurTransform κ r)
    (T : Matrix (Fin n → Fin d) (Fin n → Fin r) ℂ)
    (M : ∀ lam : Shape n, Matrix (Fin (weylDim r lam)) (Fin (weylDim d lam)) ℂ)
    (hQ : Sr.U * Tᵀ * Sd.Uᴴ = Matrix.blockDiagonal' (fun lam =>
          Matrix.kronecker (1 : Op (Fin (spechtDim lam))) (M lam)))
    (lam : Shape n) (p : Fin (spechtDim lam)) (c : Fin (weylDim r lam)) (i : Fin n → Fin d) :
    (Sr.U * Tᵀ) ⟨lam, (p, c)⟩ i = ∑ a, M lam c a * Sd.U ⟨lam, (p, a)⟩ i := by
  have h : Sr.U * Tᵀ = Matrix.blockDiagonal' (fun lam =>
          Matrix.kronecker (1 : Op (Fin (spechtDim lam))) (M lam)) * Sd.U := by
    rw [← hQ, Matrix.mul_assoc, Sd.right_unitary, Matrix.mul_one]
  rw [h, bd_mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  · intro p' _ hp
    apply Finset.sum_eq_zero
    intro a _
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Ne.symm hp]
  · simp

lemma K_eq {A B : ℕ} (M : Matrix (Fin B) (Fin A) ℂ) (u u' : Fin A → ℂ) :
    ∑ c, (∑ a, M c a * u a) * conj (∑ a', M c a' * u' a') =
      ∑ a, ∑ a', u a * (∑ c, M c a * conj (M c a')) * conj (u' a') := by
  simp only [map_sum, map_mul, Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma G_formula (Sd : SchurTransform κ d) (Sr : SchurTransform κ r)
    (T : Matrix (Fin n → Fin d) (Fin n → Fin r) ℂ)
    (M : ∀ lam : Shape n, Matrix (Fin (weylDim r lam)) (Fin (weylDim d lam)) ℂ)
    (hQ : Sr.U * Tᵀ * Sd.Uᴴ = Matrix.blockDiagonal' (fun lam =>
          Matrix.kronecker (1 : Op (Fin (spechtDim lam))) (M lam)))
    (lam : Shape n) (s : Fin (spechtDim lam)) (a a' : Fin (weylDim d lam)) :
    (Vm Sd * (T * Tᴴ) * (Vm Sd)ᴴ) ⟨lam, (s, a)⟩ ⟨lam, (s, a')⟩ =
      ∑ c, M lam c a * conj (M lam c a') := by
  set N := Sr.U * Tᵀ * Sd.Uᴴ with hN
  have h1 : Vm Sd * (T * Tᴴ) * (Vm Sd)ᴴ = (Nᴴ * N).map (starRingEnd ℂ) := by
    have e : Nᴴ * N = Sd.U * (Tᵀ)ᴴ * Tᵀ * Sd.Uᴴ := by
      rw [hN]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Sr.Uᴴ Sr.U, Sr.right_unitary, Matrix.one_mul]
    rw [e]
    simp only [Matrix.map_mul]
    have e1 : (Sd.U).map (starRingEnd ℂ) = Vm Sd := by ext; rfl
    have e2 : ((Tᵀ)ᴴ).map (starRingEnd ℂ) = T := by
      ext; simp [Matrix.conjTranspose_apply, RCLike.star_def]
    have e3 : (Tᵀ).map (starRingEnd ℂ) = Tᴴ := by
      ext; simp [Matrix.conjTranspose_apply, RCLike.star_def]
    have e4 : (Sd.Uᴴ).map (starRingEnd ℂ) = (Vm Sd)ᴴ := by
      ext; simp [Matrix.conjTranspose_apply, RCLike.star_def, Vm]
    rw [e1, e2, e3, e4, Matrix.mul_assoc (Vm Sd) T]
  rw [h1, hQ, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul, Matrix.map_apply,
    Matrix.blockDiagonal'_apply_eq]
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.mul_apply, RCLike.star_def, map_sum, mul_comm]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs
    simp [Matrix.one_apply, hs]
  · simp

lemma KE_entry (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (w : SchurIndex n r)
    (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (o o' : Fin n → Fin d × Fin r) :
    (KE Sd Sr w * X * (KE Sd Sr w)ᴴ) o o' = cc r w.1 * cc r w.1 *
      ∑ pa, ∑ pa', (Sd.U ⟨w.1, pa⟩ (fstW o) * conj (Sr.U ⟨w.1, (pa.1, w.2.2)⟩ (sndW o))) *
        (Vm Sd * X * (Vm Sd)ᴴ) ⟨w.1, (w.2.1, pa.2)⟩ ⟨w.1, (w.2.1, pa'.2)⟩ *
        (conj (Sd.U ⟨w.1, pa'⟩ (fstW o')) * Sr.U ⟨w.1, (pa'.1, w.2.2)⟩ (sndW o')) := by
  have hb : beta Sd w * X * (beta Sd w)ᴴ = Matrix.of fun pa pa' =>
      (Vm Sd * X * (Vm Sd)ᴴ) ⟨w.1, (w.2.1, pa.2)⟩ ⟨w.1, (w.2.1, pa'.2)⟩ := by
    ext pa pa'
    simp only [Matrix.of_apply, Matrix.mul_apply, beta, Matrix.conjTranspose_apply]
  have hK : KE Sd Sr w * X * (KE Sd Sr w)ᴴ =
      alpha Sd Sr w * (beta Sd w * X * (beta Sd w)ᴴ) * (alpha Sd Sr w)ᴴ := by
    unfold KE
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hK, hb]
  generalize Vm Sd * X * (Vm Sd)ᴴ = Z
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun pa' _ => ?_
  simp only [alpha, RCLike.star_def, map_mul, cc_conj, Complex.conj_conj]
  ring

lemma KE'_zero (Sd : SchurTransform κ d) (o0 : Fin n → Fin d × Fin r) (y : SchurIndex n d)
    (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hz : weylDim r y.1 = 0 → (Vm Sd * X * (Vm Sd)ᴴ) y y = 0) :
    KE' (r := r) Sd o0 y * X * (KE' Sd o0 y)ᴴ = 0 := by
  ext o o'
  by_cases h : weylDim r y.1 = 0
  · have hZ := hz h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] at hZ
    by_cases ho : o = o0
    · by_cases ho' : o' = o0
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, KE', h, ho, ho', hZ]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, KE', h, ho']
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, KE', h, ho]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, KE', h]

end RPCAux


namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma assemble {S Dd Dr : ℕ} (c2 : ℂ) (hc : 0 < S → Dr ≠ 0 → (S : ℂ) * c2 = (Dr : ℂ)⁻¹)
    (u u' : Fin S → Fin Dd → ℂ) (y y' : Fin S → Fin Dr → ℂ) (M : Matrix (Fin Dr) (Fin Dd) ℂ) :
    ∑ sb : Fin S × Fin Dr, c2 * ∑ pa : Fin S × Fin Dd, ∑ pa' : Fin S × Fin Dd,
      (u pa.1 pa.2 * conj (y pa.1 sb.2)) * (∑ c, M c pa.2 * conj (M c pa'.2)) *
        (conj (u' pa'.1 pa'.2) * y' pa'.1 sb.2) =
    ∑ p, ∑ b, ∑ p', conj (y p b) *
      ((∑ c, (∑ a, M c a * u p a) * conj (∑ a, M c a * u' p' a)) * (Dr : ℂ)⁻¹) * y' p' b := by
  simp only [K_eq]
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS; simp
  by_cases hD : Dr = 0
  · subst hD; simp
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, hc hS hD]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

end RPCAux


namespace RPCAux
open RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {d r n : ℕ}

lemma main_identity (hn : 0 < n) (hr : 1 ≤ r) (hrd : r ≤ d) {κ : SpechtModel n}
    (Sd : SchurTransform κ d) (Sr : SchurTransform κ r) (o0 : Fin n → Fin d × Fin r)
    (v : Fin d × Fin r → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : (fun i j => ∑ z : Fin r, MixedCloning.Optimal.pure v (i, z) (j, z)) = ρ) :
    QAlgorithms.krausApply (KF Sd Sr o0) (MixedCloning.Optimal.tensorPower n ρ) =
      ∫ U, (let A := MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.auxAction (d := d) U);
        A * MixedCloning.Optimal.tensorPower n (MixedCloning.Optimal.pure v) * Aᴴ)
        ∂MixedCloning.Optimal.haar r := by
  obtain ⟨M, hM⟩ := key hn hr hrd Sd Sr (Au v)
  have hX : MixedCloning.Optimal.tensorPower n ρ =
      tensor n (Au v) * (tensor n (Au v))ᴴ := by
    have h1 : ρ = Au v * (Au v)ᴴ := by
      rw [← hρ]
      ext i j
      simp [MixedCloning.Optimal.pure, Au, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def]
    rw [h1, ← tensor_conjTranspose', ← tensor_mul']
    rfl
  ext o o'
  rw [F_entry, twirl_conj hn hr Sr, twirl_entry]
  simp only [ymat_conj, Q_entry Sd Sr _ M hM]
  rw [hX]
  unfold QAlgorithms.krausApply
  rw [Matrix.sum_apply, Fintype.sum_sum_type]
  simp only [KF, Sum.elim_inl, Sum.elim_inr]
  have hz : ∀ y : SchurIndex n d,
      KE' (r := r) Sd o0 y * (tensor n (Au v) * (tensor n (Au v))ᴴ) * (KE' Sd o0 y)ᴴ = 0 := by
    intro y
    refine KE'_zero Sd o0 y _ (fun h => ?_)
    obtain ⟨lam, s, a⟩ := y
    change weylDim r lam = 0 at h
    rw [G_formula Sd Sr _ M hM]
    exact Finset.sum_eq_zero fun c _ => absurd c.isLt (by omega)
  simp only [hz, Matrix.zero_apply, Finset.sum_const_zero, add_zero, KE_entry,
    G_formula Sd Sr _ M hM]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun lam _ => ?_
  refine assemble (cc r lam * cc r lam) ?_ (fun p a => Sd.U ⟨lam, (p, a)⟩ (fstW o))
    (fun p a => Sd.U ⟨lam, (p, a)⟩ (fstW o')) (fun p b => Sr.U ⟨lam, (p, b)⟩ (sndW o))
    (fun p b => Sr.U ⟨lam, (p, b)⟩ (sndW o')) (M lam)
  intro hS hD
  rw [cc_sq]
  have h1 : (spechtDim lam : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have h2 : (weylDim r lam : ℝ) ≠ 0 := by exact_mod_cast hD
  push_cast
  field_simp

theorem main_pos (hn : 0 < n) (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∃ R : QAlgorithms.Superop (MixedCloning.Optimal.Word (Fin d) n)
      (MixedCloning.Optimal.Word (Fin d × Fin r) n), MixedCloning.Optimal.IsRPC d r n R := by
  obtain ⟨κ, hκ⟩ := schur_coordinates_exist n hn
  obtain ⟨Sd⟩ := hκ d hd
  obtain ⟨Sr⟩ := hκ r hr
  let o0 : Fin n → Fin d × Fin r := fun _ => (⟨0, hd⟩, ⟨0, hr⟩)
  refine ⟨QAlgorithms.krausApply (KF Sd Sr o0), ?_, ?_⟩
  · let e := Fintype.equivFin (SchurIndex n r ⊕ SchurIndex n d)
    refine ⟨Fintype.card (SchurIndex n r ⊕ SchurIndex n d), fun k => KF Sd Sr o0 (e.symm k),
      ?_, ?_⟩
    · unfold QAlgorithms.IsKrausFamily
      rw [Equiv.sum_comp e.symm (fun j => (KF Sd Sr o0 j)ᴴ * KF Sd Sr o0 j)]
      exact KF_norm Sd Sr o0
    · intro ρ
      unfold QAlgorithms.krausApply
      exact (Equiv.sum_comp e.symm (fun j => KF Sd Sr o0 j * ρ * (KF Sd Sr o0 j)ᴴ)).symm
  · intro ρ _ _ u _ hρ
    exact main_identity hn hr hrd Sd Sr o0 _ ρ hρ

theorem main_zero (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ R : QAlgorithms.Superop (MixedCloning.Optimal.Word (Fin d) 0)
      (MixedCloning.Optimal.Word (Fin d × Fin r) 0), MixedCloning.Optimal.IsRPC d r 0 R := by
  let E : Fin 1 → Matrix (Fin 0 → Fin d × Fin r) (Fin 0 → Fin d) ℂ :=
    fun _ => Matrix.of fun _ _ => 1
  refine ⟨QAlgorithms.krausApply E, ⟨1, E, ?_, fun _ => rfl⟩, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    ext x x'
    have hx : x = x' := Subsingleton.elim _ _
    subst hx
    simp [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  · intro ρ _ _ u _ _
    ext o o'
    rw [integral_entry _ _ (integrable_of_continuous _ _
      (((cont_aux d 0 r).matrix_mul continuous_const).matrix_mul
        (cont_aux d 0 r).matrix_conjTranspose))]
    simp [QAlgorithms.krausApply, E, Matrix.mul_apply, Matrix.conjTranspose_apply,
      MixedCloning.Optimal.tensorPower, Matrix.of_apply]

end RPCAux

open MixedCloning.Optimal in
theorem solution (d r n : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∃ R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n), IsRPC d r n R := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact RPCAux.main_zero hd hr
  · exact RPCAux.main_pos hn hd hr hrd
