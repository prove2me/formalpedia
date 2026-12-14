-- Prove2me | solution 1 for SymBreakQGT.theorem_H_8
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:51:44.821914+00:00
-- url     : https://prove2.me/submissions/9e6693df-e284-4c3c-a3eb-205c1fa22cc7

import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

/-- Split a linear map onto its image, then extend the section to the ambient space. -/
private theorem innerInverse {h : Type*} [Fintype h] [DecidableEq h]
    (A : Matrix h h ℂ) : ∃ G : Matrix h h ℂ, A * G * A = A := by
  let f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L, hL⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm L, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  have he : L (f x) = g (f.rangeRestrict x) := DFunLike.congr_fun hL (f.rangeRestrict x)
  change f (L (f x)) = f x
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))

/-- Construct the orthogonal projection onto the column space of D in the form D W. -/
private theorem projectionFactor {h k : Type*} [Fintype h] [DecidableEq h]
    [Fintype k] [DecidableEq k] (D : Matrix k h ℂ) :
    ∃ W : Matrix h k ℂ, D * W * D = D ∧ (1 - (D * W)ᴴ * (D * W)).PosSemidef := by
  obtain ⟨G, hG⟩ := innerInverse (Dᴴ * D)
  let W := G * Dᴴ
  have hs : D * W * D = D := by
    have h0 : D * (W * D - 1) = 0 := by
      apply (conjTranspose_mul_self_mul_eq_zero D _).mp
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
      simpa only [W, Matrix.mul_assoc] using hG
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at h0
  let P := D * W
  have hpp : P * Pᴴ = Pᴴ := by
    have he : P * D = D := hs
    change P * (D * (G * Dᴴ))ᴴ = (D * (G * Dᴴ))ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  have hp : Pᴴ = P := by
    have he := congrArg Matrix.conjTranspose hpp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hpp] at he
    exact he
  refine ⟨W, hs, ?_⟩
  change (1 - Pᴴ * P).PosSemidef
  have hi : P * P = P := by rwa [hp] at hpp
  have hp' := posSemidef_conjTranspose_mul_self (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at hp'
  rwa [hp, hi]

/-- Gram domination is preserved by right multiplication with the same matrix. -/
private theorem restrictGram {h k₁ k₂ l : Type*} [Fintype h] [Fintype k₁]
    [Fintype k₂] [Fintype l] {A : Matrix k₁ h ℂ} {B : Matrix k₂ h ℂ}
    (hAB : (Aᴴ * A - Bᴴ * B).PosSemidef) (T : Matrix h l ℂ) :
    ((A * T)ᴴ * (A * T) - (B * T)ᴴ * (B * T)).PosSemidef := by
  simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
    hAB.conjTranspose_mul_mul_same T

private theorem contraction {h k₁ k₂ : Type*} [Fintype h] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    (D₁ : Matrix k₁ h ℂ) (D₂ : Matrix k₂ h ℂ)
    (hD : (D₁ᴴ * D₁ - D₂ᴴ * D₂).PosSemidef) :
    ∃ K : Matrix k₂ k₁ ℂ, (1 - Kᴴ * K).PosSemidef ∧ D₂ = K * D₁ := by
  classical
  obtain ⟨W, hs, hp⟩ := projectionFactor D₁
  -- The Gram bound forces D₂ to vanish on the kernel of D₁.
  let T := 1 - W * D₁
  have ht : D₁ * T = 0 := by
    rw [show T = 1 - W * D₁ from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hs, sub_self]
  have hz : D₂ * T = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    apply le_antisymm _ (posSemidef_conjTranspose_mul_self _).nonneg
    have hb := restrictGram hD T
    rw [ht, Matrix.mul_zero] at hb
    exact hb
  refine ⟨D₂ * W, ?_, ?_⟩
  · exact le_trans (show (D₂ * W)ᴴ * (D₂ * W) ≤ (D₁ * W)ᴴ * (D₁ * W) from
      restrictGram hD W) hp
  · change D₂ * (1 - W * D₁) = 0 at hz
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hz

private theorem schur {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℂ) (N : Matrix n n ℂ) (hM : M.PosDef) (hN : N.PosDef) (Y : Matrix m n ℂ) :
    (M - Y * N * Yᴴ).PosSemidef ↔ (N⁻¹ - Yᴴ * M⁻¹ * Y).PosSemidef := by
  let _ := hM.isUnit.invertible
  let _ := hN.isUnit.invertible
  let _ := hN.inv.isUnit.invertible
  -- Take the two Schur complements of the same Hermitian block matrix.
  have h := PosDef.fromBlocks₂₂ M Y hN.inv
  rw [inv_inv_of_invertible] at h
  exact h.symm.trans (PosDef.fromBlocks₁₁ Y N⁻¹ hM)

private theorem singleMetric {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (H₁ : Matrix m₁ m₁ ℂ) (H₂ : Matrix m₂ m₂ ℂ) (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    (C₁ : Matrix m₁ p ℂ) (C₂ : Matrix m₂ p ℂ) :
    (∃ Y : Matrix m₂ m₁ ℂ, Y * C₁ = C₂ ∧ (H₂ - Y * H₁ * Yᴴ).PosSemidef) ↔
      (C₁ᴴ * H₁⁻¹ * C₁ - C₂ᴴ * H₂⁻¹ * C₂).PosSemidef := by
  constructor
  · rintro ⟨Y, rfl, hY⟩
    have h := (schur H₂ H₁ hH₂ hH₁ Y).mp hY
    simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
      h.conjTranspose_mul_mul_same C₁
  · intro hC
    -- Normalize the two weighted Gram matrices, then factor by a contraction.
    obtain ⟨B₁, hb₁⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH₁.inv.posSemidef.nonneg
    obtain ⟨B₂, hb₂⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH₂.inv.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose] at hb₁ hb₂
    have hu₂ : IsUnit B₂ := isUnit_of_mul_isUnit_right
      (show IsUnit (B₂ᴴ * B₂) from hb₂ ▸ hH₂.inv.isUnit)
    let _ := hu₂.invertible
    obtain ⟨K, hK, he⟩ := contraction (B₁ * C₁) (B₂ * C₂) (by
      simpa only [hb₁, hb₂, conjTranspose_mul, Matrix.mul_assoc] using hC)
    let Y := B₂⁻¹ * (K * B₁)
    have hY : B₂ * Y = K * B₁ := Matrix.mul_inv_cancel_left_of_invertible _ _
    refine ⟨Y, ?_, (schur H₂ H₁ hH₂ hH₁ Y).mpr ?_⟩
    · change B₂⁻¹ * (K * B₁) * C₁ = C₂
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← he, Matrix.inv_mul_cancel_left_of_invertible]
    · have hgram : Yᴴ * H₂⁻¹ * Y = (K * B₁)ᴴ * (K * B₁) := by
        rw [hb₂, ← hY, conjTranspose_mul B₂ Y]
        simp only [Matrix.mul_assoc]
      rw [hgram, hb₁]
      simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc] using hK.conjTranspose_mul_mul_same B₁

namespace QGTInterpolated
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Upper bounds achievable with one common interpolating matrix. -/
def attainable (P Q : Matrix m m ℂ) (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    Set (Matrix n n ℂ × Matrix n n ℂ) :=
  {z | ∃ Y : Matrix n m ℂ, Y * C = D ∧ Y * P * Yᴴ ≤ z.1 ∧ Y * Q * Yᴴ ≤ z.2}

omit [DecidableEq n] in
theorem blockIff {P : Matrix m m ℂ} (hP : P.PosDef)
    (A : Matrix n n ℂ) (Y : Matrix n m ℂ) :
    (fromBlocks A Y Yᴴ P⁻¹).PosSemidef ↔ Y * P * Yᴴ ≤ A := by
  let _ := hP.isUnit.invertible
  let _ := hP.inv.isUnit.invertible
  rw [PosDef.fromBlocks₂₂ A Y hP.inv, inv_inv_of_invertible]
  rfl

omit [DecidableEq n] in
theorem mixBound {P : Matrix m m ℂ} (hP : P.PosDef)
    {A B : Matrix n n ℂ} {Y Z : Matrix n m ℂ}
    (hY : Y * P * Yᴴ ≤ A) (hZ : Z * P * Zᴴ ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • Y + b • Z) * P * (a • Y + b • Z)ᴴ ≤ a • A + b • B := by
  have h := (((blockIff hP A Y).mpr hY).smul ha).add (((blockIff hP B Z).mpr hZ).smul hb)
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, ← add_smul, hab, one_smul] at h
  apply (blockIff hP _ _).mp
  simpa only [conjTranspose_add, conjTranspose_smul, star_trivial] using h

omit [DecidableEq n] in
theorem convexAttainable {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    Convex ℝ (attainable P Q C D) := by
  rintro A ⟨Y, hy, hp, hq⟩ B ⟨Z, hz, hp', hq'⟩ a b ha hb hab
  refine ⟨a • Y + b • Z, ?_, mixBound hP hp hp' ha hb hab, mixBound hQ hq hq' ha hb hab⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hy, hz, ← add_smul, hab, one_smul]

open scoped Matrix.Norms.L2Operator in
theorem psdClosed : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  simp_rw [← Matrix.nonneg_iff_posSemidef]
  exact CStarAlgebra.isClosed_nonneg

open scoped Matrix.Norms.Elementwise

omit [DecidableEq m] [DecidableEq n] in
theorem normBound {A : Matrix n n ℂ} {Z : Matrix n m ℂ} (h : Z * Zᴴ ≤ A) :
    ‖Z‖ ≤ Real.sqrt ‖A‖ := by
  apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i j
  apply Real.le_sqrt_of_sq_le
  have hd := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := i))).1
  rw [Matrix.sub_apply, Complex.sub_re, sub_nonneg, Matrix.mul_apply, Complex.re_sum] at hd
  simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hd
  exact (Finset.single_le_sum (f := fun k => ‖Z i k‖ ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (hd.trans
      ((Complex.re_le_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm A)))

omit [DecidableEq n] in
theorem extractBounded {P : Matrix m m ℂ} (hP : P.PosDef)
    (A : ℕ → Matrix n n ℂ) {X : Matrix n n ℂ} (ha : Tendsto A atTop (𝓝 X))
    (Y : ℕ → Matrix n m ℂ) (hy : ∀ j, Y j * P * (Y j)ᴴ ≤ A j) :
    ∃ L : Matrix n m ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 L) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have hu : IsUnit Bᴴ := isUnit_of_mul_isUnit_left (show IsUnit (Bᴴ * B) from hB ▸ hP.isUnit)
  let _ := hu.invertible
  obtain ⟨c, hc⟩ := ha.norm.bddAbove_range
  let Z := fun i => Y i * Bᴴ
  have hz (i : ℕ) : Z i ∈ Metric.closedBall (0 : Matrix n m ℂ) (Real.sqrt c) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (normBound (A := A i) ?_).trans (Real.sqrt_le_sqrt (hc (Set.mem_range_self i)))
    simpa only [Z, hB, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hy i
  obtain ⟨T, _, φ, hφ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  refine ⟨T * (Bᴴ)⁻¹, φ, hφ, ?_⟩
  have hcont : Continuous fun W : Matrix n m ℂ => W * (Bᴴ)⁻¹ :=
    continuous_id.matrix_mul continuous_const
  have hv := (hcont.tendsto T).comp ht
  simpa only [Function.comp_def, Z, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
    Matrix.mul_one] using hv

omit [DecidableEq n] in
theorem closedAttainable {P : Matrix m m ℂ} (hP : P.PosDef) (Q : Matrix m m ℂ)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    IsClosed (attainable P Q C D) := by
  let _ : FirstCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (FirstCountableTopology (n → n → ℂ))
  classical
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  change ∀ i, ∃ Y : Matrix n m ℂ, Y * C = D ∧ Y * P * Yᴴ ≤ (u i).1 ∧ Y * Q * Yᴴ ≤ (u i).2 at hu
  choose Y hy hp hq using hu
  obtain ⟨L, φ, hφ, hl⟩ := extractBounded hP _ hx.fst_nhds Y hp
  have he : IsClosed {W : Matrix n m ℂ | W * C = D} :=
    isClosed_eq (continuous_id.matrix_mul continuous_const) continuous_const
  have bound (H : Matrix m m ℂ) (a : ℕ → Matrix n n ℂ) {A : Matrix n n ℂ}
      (ha : Tendsto a atTop (𝓝 A)) (hb : ∀ j, Y j * H * (Y j)ᴴ ≤ a j) :
      L * H * Lᴴ ≤ A := by
    have hf : Continuous fun W : Matrix n m ℂ => W * H * Wᴴ :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose
    exact psdClosed.mem_of_tendsto ((ha.comp hφ.tendsto_atTop).sub ((hf.tendsto L).comp hl))
      (Eventually.of_forall fun j => hb (φ j))
  exact ⟨L, he.mem_of_tendsto hl (Eventually.of_forall fun j => hy (φ j)),
    bound P _ hx.fst_nhds hp, bound Q _ hx.snd_nhds hq⟩

/-- A positive functional, restricted to Hermitian matrices, is a trace pairing.
We use twice the real part to avoid a normalization in the symmetrization. -/
theorem traceRepresentation (f : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (hf : ∀ A : Matrix n n ℂ, A.PosSemidef → 0 ≤ (f A).re) :
    ∃ R : Matrix n n ℂ, R.PosSemidef ∧
      ∀ A : Matrix n n ℂ, A.IsHermitian → (R * A).trace.re = 2 * (f A).re := by
  let M : Matrix n n ℂ := Matrix.of fun i j => f (Matrix.single j i 1)
  have hm (A : Matrix n n ℂ) : (M * A).trace = f A := by
    induction A using Matrix.induction_on' with
    | h_zero => rw [Matrix.mul_zero, trace_zero, map_zero]
    | h_add _ _ hp hq => rw [Matrix.mul_add, trace_add, hp, hq, map_add]
    | h_std_basis i j z =>
      rw [trace_mul_single]
      have hz : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hz, map_smul, smul_eq_mul, mul_comm z]
      rfl
  let R := M + Mᴴ
  have he (A : Matrix n n ℂ) (hA : A.IsHermitian) :
      (R * A).trace = ((2 * (f A).re : ℝ) : ℂ) := by
    have he' : (Mᴴ * A).trace = star (M * A).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, trace_mul_comm]
    rw [show R = M + Mᴴ from rfl, Matrix.add_mul, trace_add, he', hm]
    exact Complex.add_conj _
  refine ⟨R, ?_, fun A ha => by rw [he A ha, Complex.ofReal_re]⟩
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · change (M + Mᴴ)ᴴ = M + Mᴴ
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  intro x
  have hx := posSemidef_vecMulVec_self_star x
  rw [dotProduct_comm, ← trace_vecMulVec, ← mul_vecMulVec, he _ hx.isHermitian,
    Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (by norm_num) (hf _ hx), rfl⟩

/-- Growth along a positive ray forces nonnegative slope. -/
theorem slope {u v t : ℝ} (h : ∀ a : ℝ, 0 ≤ a → t < u + a * v) : 0 ≤ v := by
  by_contra! hv
  have hu := h 0 le_rfl
  rw [zero_mul, add_zero] at hu
  have hn := h ((t-u)/v) (div_nonneg_of_nonpos (sub_nonpos.mpr hu.le) hv.le)
  rw [div_mul_cancel₀ _ (ne_of_lt hv)] at hn
  linarith

/-- Diagonalize two positive forms by one change of variables after normalizing
their sum. The complementary weights lie in the closed unit interval. -/
theorem simultaneous {R S : Matrix n n ℂ} (hr : R.PosSemidef) (hs : S.PosSemidef)
    (h : (R + S).PosDef) :
    ∃ (T : Matrix n n ℂ) (t : n → ℝ), IsUnit T ∧ (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      R = Tᴴ * diagonal (fun i => (t i : ℂ)) * T ∧
      S = Tᴴ * diagonal (fun i => ((1 - t i : ℝ) : ℂ)) * T := by
  obtain ⟨L, hl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hl
  have hu : IsUnit L := isUnit_of_mul_isUnit_right (show IsUnit (Lᴴ * L) from hl ▸ h.isUnit)
  let _ := hu.invertible
  let M := L⁻¹ᴴ * R * L⁻¹
  have hm : M.PosSemidef := hr.conjTranspose_mul_mul_same _
  let U := hm.isHermitian.eigenvectorUnitary
  let t := hm.isHermitian.eigenvalues
  let E := diagonal fun i => (t i : ℂ)
  have hd : M = (U : Matrix n n ℂ) * E * (U : Matrix n n ℂ)ᴴ := by
    have hsp := hm.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    exact hsp
  let T := (U : Matrix n n ℂ)ᴴ * L
  have ht : IsUnit T := (Unitary.isUnit_coe (U := U)).star.mul hu
  have h1 : Tᴴ * T = R + S := by
    have hU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [hl, show T = (U : Matrix n n ℂ)ᴴ * L from rfl, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ L, hU, Matrix.one_mul]
  have hR : R = Tᴴ * E * T := by
    have hcon : Lᴴ * M * L = R := by
      have he : Lᴴ * L⁻¹ᴴ = 1 := by
        rw [← conjTranspose_mul, Matrix.inv_mul_of_invertible, conjTranspose_one]
      unfold M
      rw [← Matrix.mul_assoc Lᴴ _ L⁻¹, Matrix.inv_mul_cancel_right_of_invertible,
        ← Matrix.mul_assoc, he, Matrix.one_mul]
    rw [hd] at hcon
    simpa only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hcon.symm
  have hS : S = Tᴴ * (1 - E) * T := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h1, ← hR, add_sub_cancel_left]
  have hp : (1 - E).PosSemidef := by
    apply ht.posSemidef_star_left_conjugate_iff.mp
    rw [Matrix.star_eq_conjTranspose, ← hS]
    exact hs
  refine ⟨T, t, ht, fun i => ⟨hm.eigenvalues_nonneg i, ?_⟩, hR, ?_⟩
  · have hi := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1
    rwa [Matrix.sub_apply, Complex.sub_re, Matrix.one_apply_eq, Complex.one_re,
      show E = diagonal (fun j => (t j : ℂ)) from rfl, diagonal_apply_eq, Complex.ofReal_re,
      sub_nonneg] at hi
  · have he : 1 - E = diagonal (fun i => ((1 - t i : ℝ) : ℂ)) := by
      rw [← diagonal_one, show E = diagonal (fun j => (t j : ℂ)) from rfl, diagonal_sub]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← he]
    exact hS


/-- The value of a trace pairing splits over rows in diagonal coordinates. -/
theorem rowTrace (T A : Matrix n n ℂ) (t : n → ℝ) :
    ((Tᴴ * diagonal (fun i => (t i : ℂ)) * T) * A).trace.re =
      ∑ i, t i * ((T * A * Tᴴ) i i).re := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm Tᴴ, Matrix.mul_assoc,
    Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq m] [DecidableEq n] in
theorem sameRow (T : Matrix n n ℂ) (P : Matrix m m ℂ) (Y Z : Matrix n m ℂ) (i : n)
    (h : ∀ j, (T * Y) i j = (T * Z) i j) :
    (T * (Y * P * Yᴴ) * Tᴴ) i i = (T * (Z * P * Zᴴ) * Tᴴ) i i := by
  have eq (W : Matrix n m ℂ) :
      T * (W * P * Wᴴ) * Tᴴ = (T * W) * P * (T * W)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [eq Y, eq Z]
  simp only [Matrix.mul_apply, conjTranspose_apply, h]

omit [DecidableEq m] [DecidableEq n] in
theorem weightedRow (T : Matrix n n ℂ) (P Q : Matrix m m ℂ) (A B : Matrix n n ℂ)
    (Y : Matrix n m ℂ) (t : ℝ) (i : n)
    (h : Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ ≤
      (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) :
    t * ((T * (Y * P * Yᴴ) * Tᴴ) i i).re + (1 - t) * ((T * (Y * Q * Yᴴ) * Tᴴ) i i).re ≤
    t * ((T * A * Tᴴ) i i).re + (1 - t) * ((T * B * Tᴴ) i i).re := by
  have h0 := (Complex.nonneg_iff.mp
    (((Matrix.le_iff.mp h).mul_mul_conjTranspose_same T).diag_nonneg (i := i))).1
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] using h0

omit [DecidableEq m] in
theorem weightedWitness (P Q : Matrix m m ℂ) (A B : Matrix n n ℂ)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ Y : Matrix n m ℂ, Y * C = D ∧
      Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ ≤
      (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B)
    {R S : Matrix n n ℂ} (hr : R.PosSemidef) (hs : S.PosSemidef)
    (hrs : (R + S).PosDef) :
    ∃ Y : Matrix n m ℂ, Y * C = D ∧
      (R * (Y * P * Yᴴ)).trace.re + (S * (Y * Q * Yᴴ)).trace.re ≤
      (R * A).trace.re + (S * B).trace.re := by
  obtain ⟨T, t, ht, hmem, hR, hS⟩ := simultaneous hr hs hrs
  let _ := ht.invertible
  choose Z hz he using fun i => h (t i) (hmem i)
  -- Row i needs only the witness for t i. Put those rows in the same matrix.
  let W := Matrix.of fun i j => (T * Z i) i j
  let Y := T⁻¹ * W
  have hty : T * Y = W := Matrix.mul_inv_cancel_left_of_invertible _ _
  have row (i : n) (j : m) : (T * Y) i j = (T * Z i) i j := by rw [hty]; rfl
  have hw : W * C = T * D := by
    ext i j
    change (T * Z i * C) i j = _
    rw [Matrix.mul_assoc, hz]
  refine ⟨Y, ?_, ?_⟩
  · change T⁻¹ * W * C = D
    rw [Matrix.mul_assoc, hw, Matrix.inv_mul_cancel_left_of_invertible]
  rw [hR, hS, rowTrace, rowTrace, rowTrace, rowTrace, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sameRow T P Y (Z i) i (row i), sameRow T Q Y (Z i) i (row i)]
  exact weightedRow T P Q A B (Z i) (t i) i (he i)


/-- Separate an infeasible pair by two positive trace weights. -/
theorem separate {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ)
    {Z : Matrix n m ℂ} (hz : Z * C = D)
    (hn : (A, B) ∉ attainable P Q C D) :
    ∃ (R S : Matrix n n ℂ) (u : ℝ), R.PosSemidef ∧ S.PosSemidef ∧
      (R * A).trace.re + (S * B).trace.re < u ∧
      ∀ Y : Matrix n m ℂ, Y * C = D →
        u < (R * (Y * P * Yᴴ)).trace.re + (S * (Y * Q * Yᴴ)).trace.re := by
  let _ : LocallyConvexSpace ℝ (Matrix n n ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (n → n → ℂ))
  obtain ⟨f, u, hu, hf⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    (convexAttainable hP hQ C D) (closedAttainable hP Q C D) hn
  change (f (A, B)).re < u at hu
  change ∀ z ∈ attainable P Q C D, u < (f z).re at hf
  let W := (Z * P * Zᴴ, Z * Q * Zᴴ)
  have hpos (L M : Matrix n n ℂ) (hl : L.PosSemidef) (hm : M.PosSemidef) :
      0 ≤ (f (L, M)).re := by
    apply slope (u := (f W).re) (t := u)
    intro a ha
    have hp : 0 ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, rfl⟩
    have hx : W + (a : ℂ) • (L, M) ∈ attainable P Q C D :=
      ⟨Z, hz, le_add_of_nonneg_right (hl.smul hp).nonneg,
        le_add_of_nonneg_right (hm.smul hp).nonneg⟩
    have hv := hf _ hx
    simpa only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hv
  let g := f.toLinearMap.comp (LinearMap.inl ℂ (Matrix n n ℂ) (Matrix n n ℂ))
  let k := f.toLinearMap.comp (LinearMap.inr ℂ (Matrix n n ℂ) (Matrix n n ℂ))
  obtain ⟨R, hr, hg⟩ := traceRepresentation g (fun L hl => hpos L 0 hl .zero)
  obtain ⟨S, hs, hk⟩ := traceRepresentation k (fun M hm => hpos 0 M .zero hm)
  have split (L M : Matrix n n ℂ) (hl : L.IsHermitian) (hm : M.IsHermitian) :
      (R * L).trace.re + (S * M).trace.re = 2 * (f (L, M)).re := by
    rw [hg L hl, hk M hm, ← mul_add, ← Complex.add_re]
    change 2 * (f (L, 0) + f (0, M)).re = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨R, S, 2*u, hr, hs, ?_, fun Y hy => ?_⟩
  · rw [split A B hA.isHermitian hB.isHermitian]
    exact mul_lt_mul_of_pos_left hu (by norm_num)
  · rw [split _ _ (hP.posSemidef.mul_mul_conjTranspose_same Y).isHermitian
      (hQ.posSemidef.mul_mul_conjTranspose_same Y).isHermitian]
    exact mul_lt_mul_of_pos_left (hf _ ⟨Y, hy, le_rfl, le_rfl⟩) (by norm_num)


theorem perturb {R S A B : Matrix n n ℂ} {u : ℝ}
    (h : (R * A).trace.re + (S * B).trace.re < u) :
    ∃ ε : ℝ, 0 < ε ∧
      ((R + ε • (1 : Matrix n n ℂ)) * A).trace.re + (S * B).trace.re < u := by
  have hc : Continuous fun ε : ℝ =>
      (R * A).trace.re + ε * A.trace.re + (S * B).trace.re :=
    (continuous_const.add (continuous_id.mul continuous_const)).add continuous_const
  have hs : (R * A).trace.re + 0 * A.trace.re + (S * B).trace.re < u := by simpa using h
  have hε := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).eventually (gt_mem_nhds hs)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, he, ht⟩ := (hpos.and hε).exists
  refine ⟨ε, he, ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact ht

/-- Passing from individual weights to one common interpolant. -/
theorem commonWitness {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (C : Matrix m p ℂ) (D : Matrix n p ℂ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ Y : Matrix n m ℂ, Y * C = D ∧
      Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ ≤
      (t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) :
    (A, B) ∈ attainable P Q C D := by
  by_contra hn
  obtain ⟨Z, hz, _⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨R, S, u, hr, hs, hlt, hsep⟩ := separate hP hQ hA hB C D hz hn
  -- Add a small positive multiple of the identity to the first dual weight.
  obtain ⟨ε, he, hε⟩ := perturb hlt
  have hr' : (R + ε • (1 : Matrix n n ℂ)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul he).add_posSemidef hr
  obtain ⟨Y, hy, hw⟩ := weightedWitness P Q A B C D h hr'.posSemidef hs
    (hr'.add_posSemidef hs)
  have hn0 := (Complex.nonneg_iff.mp
    (hP.posSemidef.mul_mul_conjTranspose_same Y).trace_nonneg).1
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hw
  linarith only [hsep Y hy, hw, hε, mul_nonneg he.le hn0]

omit [Fintype m] [DecidableEq m] in
theorem mixPositive {P Q : Matrix m m ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q).PosDef := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simpa using hQ
  · have hp : (0 : ℂ) < (t : ℂ) := by exact_mod_cast h
    have hq : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht.2, rfl⟩
    exact (hP.smul hp).add_posSemidef (hQ.posSemidef.smul hq)

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem boundMix {P Q : Matrix m m ℂ} {A B : Matrix n n ℂ} {Y : Matrix n m ℂ}
    (hp : (A - Y * P * Yᴴ).PosSemidef) (hq : (B - Y * Q * Yᴴ).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B -
      Y * ((t : ℂ) • P + ((1 - t : ℝ) : ℂ) • Q) * Yᴴ).PosSemidef := by
  have h1 : 0 ≤ (t : ℂ) := Complex.nonneg_iff.mpr ⟨ht.1, rfl⟩
  have h2 : 0 ≤ ((1 - t : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht.2, rfl⟩
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact (hp.smul h1).add (hq.smul h2)

end QGTInterpolated

open QGTInterpolated

private theorem twoMetrics {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (P₁ Q₁ : Matrix m₁ m₁ ℂ) (P₂ Q₂ : Matrix m₂ m₂ ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef)
    (C₁ : Matrix m₁ p ℂ) (C₂ : Matrix m₂ p ℂ) :
    (∃ Y : Matrix m₂ m₁ ℂ, Y * C₁ = C₂ ∧ (P₂ - Y * P₁ * Yᴴ).PosSemidef ∧
        (Q₂ - Y * Q₁ * Yᴴ).PosSemidef) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (C₁ᴴ * ((t : ℂ) • P₁ + ((1 - t : ℝ) : ℂ) • Q₁)⁻¹ * C₁ -
          C₂ᴴ * ((t : ℂ) • P₂ + ((1 - t : ℝ) : ℂ) • Q₂)⁻¹ * C₂).PosSemidef := by
  constructor
  · rintro ⟨Y, hy, hp, hq⟩ t ht
    exact (singleMetric _ _ (mixPositive hP₁ hQ₁ ht) (mixPositive hP₂ hQ₂ ht) C₁ C₂).mp
      ⟨Y, hy, boundMix hp hq ht⟩
  · intro h
    apply commonWitness hP₁ hQ₁ hP₂ hQ₂ C₁ C₂
    intro t ht
    exact (singleMetric _ _ (mixPositive hP₁ hQ₁ ht) (mixPositive hP₂ hQ₂ ht) C₁ C₂).mpr (h t ht)

namespace QGTReal
variable {m n p : Type*}

/-- Complexification and the Hermitian pencil associated to real data. -/
def cx (A : Matrix n m ℝ) : Matrix n m ℂ := A.map (fun x : ℝ => (x : ℂ))
def bar (A : Matrix n m ℂ) : Matrix n m ℂ := Aᴴᵀ
def pencil (V Ω : Matrix m m ℝ) (t : ℝ) : Matrix m m ℂ :=
  cx V + (Complex.I * (t : ℂ)) • cx Ω

theorem cx_mul [Fintype m] (X : Matrix n m ℝ) (A : Matrix m p ℝ) :
    cx (X * A) = cx X * cx A :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cx_inj (A B : Matrix n m ℝ) (h : cx A = cx B) : A = B := by
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

theorem cx_star (X : Matrix n m ℝ) : (cx X)ᴴ = (cx X)ᵀ := by
  ext i j
  simp [cx]

theorem bar_cx (X : Matrix n m ℝ) : bar (cx X) = cx X := by
  rw [bar, cx_star, transpose_transpose]

theorem bar_mul [Fintype m] (X : Matrix n m ℂ) (A : Matrix m p ℂ) :
    bar (X * A) = bar X * bar A := by
  rw [bar, conjTranspose_mul, transpose_mul]
  rfl

theorem bar_star (X : Matrix n m ℂ) : bar Xᴴ = (bar X)ᴴ := by
  rw [bar, bar, transpose_conjTranspose, conjTranspose_transpose]

theorem bar_pencil (V Ω : Matrix m m ℝ) (t : ℝ) :
    bar (pencil V Ω t) = pencil V Ω (-t) := by
  ext i j
  simp [pencil, bar, cx]

theorem pencil_one (V Ω : Matrix m m ℝ) : pencil V Ω 1 = cx V + Complex.I • cx Ω := by
  simp [pencil]

theorem pencil_zero (V Ω : Matrix m m ℝ) : pencil V Ω 0 = cx V := by
  simp [pencil]

theorem pencil_mix (V Ω : Matrix m m ℝ) (s t a : ℝ) :
    (a : ℂ) • pencil V Ω s + ((1 - a : ℝ) : ℂ) • pencil V Ω t =
      pencil V Ω (a * s + (1 - a) * t) := by
  ext i j
  simp only [pencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
  ring

theorem pencil_neg {V Ω : Matrix m m ℝ}
    (hv : V.PosDef) (hΩ : Ωᵀ = -Ω) (h : (pencil V Ω 1).PosSemidef) :
    (pencil V Ω (-1)).PosSemidef := by
  have hv' := hv.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hv'
  have he : pencil V Ω (-1) = (pencil V Ω 1)ᵀ := by
    ext i j
    have hij : V j i = V i j := congrFun (congrFun hv' i) j
    have hji : Ω j i = - Ω i j := congrFun (congrFun hΩ i) j
    simp [pencil, cx, hij, hji]
  rw [he]
  exact h.transpose

/-- Interior points are strictly positive even if the two endpoint forms are singular. -/
theorem pencil_pd [Fintype m] [DecidableEq m] {V Ω : Matrix m m ℝ}
    (hv : V.PosDef) (hΩ : Ωᵀ = -Ω) (h : (pencil V Ω 1).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : (pencil V Ω t).PosDef := by
  have hm := pencil_neg hv hΩ h
  have h0 : (pencil V Ω 0).PosDef := by
    have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    have hhalf' : (0 : ℂ) ≤ ((1 - 1 / 2 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    have hs := (h.smul hhalf).add (hm.smul hhalf')
    rw [pencil_mix, show (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * -1 = 0 by norm_num] at hs
    rw [hs.posDef_iff_isUnit, pencil_zero]
    exact hv.isUnit.map (RingHom.mapMatrix Complex.ofRealHom)
  rcases le_total 0 t with ht' | ht'
  · have h1 : (0 : ℂ) < ((1 - t : ℝ) : ℂ) := by exact_mod_cast sub_pos.mpr ht.2
    have h2 : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht'
    have hy := (h0.smul h1).add_posSemidef (h.smul h2)
    rwa [add_comm, pencil_mix, mul_zero, add_zero, mul_one] at hy
  · have h1 : (0 : ℂ) < ((1 - -t : ℝ) : ℂ) := by exact_mod_cast (by linarith [ht.1] : 0 < 1 - -t)
    have h2 : (0 : ℂ) ≤ ((-t : ℝ) : ℂ) := by exact_mod_cast neg_nonneg.mpr ht'
    have hy := (h0.smul h1).add_posSemidef (hm.smul h2)
    rwa [add_comm, pencil_mix, mul_zero, add_zero, neg_mul_neg, mul_one] at hy

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {V Ω : Matrix m m ℝ} {W Ψ : Matrix n n ℝ} {X : Matrix n m ℂ}

/-- Feasibility of a matrix for one point of the pencil. -/
def feasible (V Ω : Matrix m m ℝ) (W Ψ : Matrix n n ℝ) (X : Matrix n m ℂ) (t : ℝ) : Prop :=
  X * pencil V Ω t * Xᴴ ≤ pencil W Ψ t

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem conjugate {t : ℝ} (h : feasible V Ω W Ψ X t) :
    feasible V Ω W Ψ (bar X) (-t) := by
  have h' : (bar (pencil W Ψ t - X * pencil V Ω t * Xᴴ)).PosSemidef :=
    (Matrix.le_iff.mp h).conjTranspose.transpose
  have hsub (A B : Matrix n n ℂ) : bar (A - B) = bar A - bar B := by
    rw [bar, bar, bar, conjTranspose_sub, transpose_sub]
  rw [hsub, bar_mul, bar_mul, bar_star, bar_pencil, bar_pencil] at h'
  exact h'

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem interpolate {s t a : ℝ} (hs : feasible V Ω W Ψ X s) (ht : feasible V Ω W Ψ X t)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : feasible V Ω W Ψ X (a * s + (1-a) * t) := by
  have h := boundMix (Matrix.le_iff.mp hs) (Matrix.le_iff.mp ht) ha
  rw [pencil_mix, pencil_mix] at h
  exact h

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem center {s : ℝ} (hs : feasible V Ω W Ψ X s) (ht : feasible V Ω W Ψ X (-s)) :
    feasible V Ω W Ψ X 0 := by
  have h := interpolate hs ht (a := 1/2) ⟨by norm_num, by norm_num⟩
  rwa [show (1 / 2 : ℝ) * s + (1 - 1/2) * -s = 0 by ring] at h

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem allPoints {Y : Matrix n m ℝ} (h : feasible V Ω W Ψ (cx Y) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : feasible V Ω W Ψ (cx Y) t := by
  have hm := conjugate h
  rw [bar_cx] at hm
  have he := interpolate h hm (a := (1 + t)/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rwa [show (1 + t)/2 * 1 + (1 - (1 + t)/2) * -1 = t by ring] at he

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem realAverage (Y : Matrix n m ℂ) :
    (1/2 : ℝ) • Y + (1/2 : ℝ) • bar Y = cx (Y.map Complex.re) := by
  ext i j
  simp only [cx, bar, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    transpose_apply, conjTranspose_apply, Complex.real_smul, Complex.star_def,
    ← mul_add, Complex.add_conj, ← Complex.ofReal_mul, Complex.ofReal_inj]
  ring

omit [DecidableEq n] in
theorem realWitness {s : ℝ} (hs : (pencil V Ω s).PosDef)
    {C : Matrix m p ℝ} {D : Matrix n p ℝ} (he : X * cx C = cx D)
    (hp : feasible V Ω W Ψ X s) (hm : feasible V Ω W Ψ X (-s)) :
    ∃ Z : Matrix n m ℂ, bar Z = Z ∧ Z * cx C = cx D ∧
      feasible V Ω W Ψ Z s ∧ feasible V Ω W Ψ Z 0 := by
  have hm' := conjugate hm
  rw [neg_neg] at hm'
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  have ha : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hy := mixBound hs (show X * pencil V Ω s * Xᴴ ≤ pencil W Ψ s from hp)
    (show bar X * pencil V Ω s * (bar X)ᴴ ≤ pencil W Ψ s from hm') hh hh ha
  rw [← add_smul, ha, one_smul, realAverage] at hy
  have hf : feasible V Ω W Ψ (cx (X.map Complex.re)) s := hy
  have hn := conjugate hf
  rw [bar_cx] at hn
  refine ⟨cx (X.map Complex.re), bar_cx _, ?_, hf, center hf hn⟩
  have he' := congrArg bar he
  rw [bar_mul, bar_cx, bar_cx] at he'
  rw [← realAverage, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, he, he', ← add_smul,
    ha, one_smul]


omit [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] in
theorem continuousPencil (V Ω : Matrix m m ℝ) : Continuous (pencil V Ω) :=
  continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)

omit [DecidableEq m] in
theorem feasibleLimit {r : ℕ → ℝ} {s : ℝ} (hr : Tendsto r atTop (𝓝 s))
    {Y : ℕ → Matrix n m ℂ} {Z : Matrix n m ℂ} (hy : Tendsto Y atTop (𝓝 Z))
    (h : ∀ i, feasible V Ω W Ψ (Y i) (r i)) : feasible V Ω W Ψ Z s := by
  have hf : Continuous fun w : ℝ × Matrix n m ℂ =>
      pencil W Ψ w.1 - w.2 * pencil V Ω w.1 * w.2ᴴ :=
    ((continuousPencil W Ψ).comp continuous_fst).sub
      ((continuous_snd.matrix_mul ((continuousPencil V Ω).comp continuous_fst)).matrix_mul
        continuous_snd.matrix_conjTranspose)
  exact psdClosed.mem_of_tendsto ((hf.tendsto (s, Z)).comp (hr.prodMk_nhds hy))
    (Eventually.of_forall fun i => h i)

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem realOfFixed {Z : Matrix n m ℂ} (hz : bar Z = Z) : cx (Z.map Complex.re) = Z := by
  rw [← realAverage, hz, ← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]

/-- Compactness at the central metric allows singular endpoint forms. -/
theorem endpoint (h0 : (pencil V Ω 0).PosDef)
    (C : Matrix m p ℝ) (D : Matrix n p ℝ)
    (h : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ∃ Z : Matrix n m ℂ, bar Z = Z ∧ Z * cx C = cx D ∧
      feasible V Ω W Ψ Z s ∧ feasible V Ω W Ψ Z 0) :
    ∃ X : Matrix n m ℝ, X * C = D ∧ feasible V Ω W Ψ (cx X) 1 := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  let r := fun j => max (u j) 0
  have hr (j : ℕ) : r j ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_max_of_lt_right (by norm_num), max_lt (hu j) zero_lt_one⟩
  have hr' : Tendsto r atTop (𝓝 1) := by
    simpa only [max_eq_left zero_le_one] using
      hlim.max (tendsto_const_nhds (x := (0 : ℝ)))
  choose Y hb he hp hc using fun j => h (r j) (hr j)
  obtain ⟨Z, φ, hφ, hz⟩ := extractBounded h0 (fun _ => pencil W Ψ 0)
    tendsto_const_nhds Y hc
  have hreal : IsClosed {A : Matrix n m ℂ | bar A = A} :=
    isClosed_eq continuous_id.matrix_conjTranspose.matrix_transpose continuous_id
  have hlinear : IsClosed {A : Matrix n m ℂ | A * cx C = cx D} :=
    isClosed_eq (continuous_id.matrix_mul continuous_const) continuous_const
  have hb' : bar Z = Z := hreal.mem_of_tendsto hz (Eventually.of_forall fun i => hb (φ i))
  have he' : Z * cx C = cx D := hlinear.mem_of_tendsto hz (Eventually.of_forall fun i => he (φ i))
  refine ⟨Z.map Complex.re, cx_inj _ _ ?_, ?_⟩
  · rw [cx_mul, realOfFixed hb', he']
  rw [realOfFixed hb']
  exact feasibleLimit (hr'.comp hφ.tendsto_atTop) hz (fun i => hp (φ i))

/-- Apply the two-metric interpolation theorem at opposite points of each
strictly interior interval, then make the witness real and take a limit. -/
theorem criterion [Fintype p]
    (hv : V.PosDef) (hw : W.PosDef) (hΩ : Ωᵀ = -Ω) (hΨ : Ψᵀ = -Ψ)
    (h₁ : (pencil V Ω 1).PosSemidef) (h₂ : (pencil W Ψ 1).PosSemidef)
    (C : Matrix m p ℝ) (D : Matrix n p ℝ) :
    (∃ X : Matrix n m ℝ, X * C = D ∧ feasible V Ω W Ψ (cx X) 1) ↔
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ((cx C)ᴴ * (pencil V Ω t)⁻¹ * cx C -
          (cx D)ᴴ * (pencil W Ψ t)⁻¹ * cx D).PosSemidef := by
  have hp (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) := pencil_pd hv hΩ h₁ ht
  have hq (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) := pencil_pd hw hΨ h₂ ht
  constructor
  · rintro ⟨X, he, hx⟩ t ht
    apply (singleMetric _ _ (hp _ ht) (hq _ ht) (cx C) (cx D)).mp
    exact ⟨cx X, by rw [← cx_mul, he], allPoints hx ht⟩
  · intro h
    apply endpoint (hp 0 ⟨by norm_num, by norm_num⟩) C D
    intro s hs
    have hn : -s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hi := twoMetrics _ _ _ _ (hp _ hs) (hp _ hn) (hq _ hs) (hq _ hn) (cx C) (cx D)
    have hu (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
        a * s + (1 - a) * -s ∈ Set.Ioo (-1 : ℝ) 1 :=
      convex_Ioo (-1 : ℝ) 1 hs hn ha.1 (sub_nonneg.mpr ha.2) (by ring)
    simp_rw [pencil_mix] at hi
    obtain ⟨Y, he, hplus, hminus⟩ := hi.mpr (fun a ha => h _ (hu a ha))
    exact realWitness (hp _ hs) he hplus hminus

end QGTReal

open QGTReal

theorem solution {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (V₁ Ω₁ : Matrix m₁ m₁ ℝ) (V₂ Ω₂ : Matrix m₂ m₂ ℝ)
    (hV₁ : V₁.PosDef) (hV₂ : V₂.PosDef) (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂)
    (h₁ : (V₁.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₁.map (fun x : ℝ => (x : ℂ))).PosSemidef)
    (h₂ : (V₂.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₂.map (fun x : ℝ => (x : ℂ))).PosSemidef)
    (A₁ : Matrix m₁ p ℝ) (A₂ : Matrix m₂ p ℝ) :
    (∃ X : Matrix m₂ m₁ ℝ, X * A₁ = A₂ ∧
        (V₂.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₂.map (fun x : ℝ => (x : ℂ)) -
          X.map (fun x : ℝ => (x : ℂ)) * (V₁.map (fun x : ℝ => (x : ℂ)) + Complex.I • Ω₁.map (fun x : ℝ => (x : ℂ))) * (X.map (fun x : ℝ => (x : ℂ)))ᵀ).PosSemidef) ↔
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ((A₁.map (fun x : ℝ => (x : ℂ)))ᵀ * (V₁.map (fun x : ℝ => (x : ℂ)) + (Complex.I * (t : ℂ)) • Ω₁.map (fun x : ℝ => (x : ℂ)))⁻¹ * A₁.map (fun x : ℝ => (x : ℂ)) -
          (A₂.map (fun x : ℝ => (x : ℂ)))ᵀ * (V₂.map (fun x : ℝ => (x : ℂ)) + (Complex.I * (t : ℂ)) • Ω₂.map (fun x : ℝ => (x : ℂ)))⁻¹ *
            A₂.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have hp : (pencil V₁ Ω₁ 1).PosSemidef := by rw [pencil_one]; exact h₁
  have hq : (pencil V₂ Ω₂ 1).PosSemidef := by rw [pencil_one]; exact h₂
  have h := criterion hV₁ hV₂ hΩ₁ hΩ₂ hp hq A₁ A₂
  simp only [feasible, Matrix.le_iff, cx_star, pencil_one] at h
  exact h
