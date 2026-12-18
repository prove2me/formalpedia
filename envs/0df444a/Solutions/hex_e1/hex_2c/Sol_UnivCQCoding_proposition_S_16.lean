-- Prove2me | solution 1 for UnivCQCoding.proposition_S_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:46:50.160911+00:00
-- url     : https://prove2.me/submissions/1b5dbe7e-2b86-465f-ac82-ae5b66449268

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences
import Definitions.hex_db.hex_0f.Def_UnivCQCoding_UniversalDecoder

open Matrix
open scoped ComplexOrder

open UnivCQCoding

set_option linter.unusedSectionVars false

namespace UnivCQAux39S

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_spectrum_diagonal (d : ι → ℝ) (i : ι) :
    d i ∈ spectrum ℝ (diagonal (fun j => (d j : ℂ))) := by
  rw [spectrum.mem_iff, Matrix.algebraMap_eq_diagonal]
  rw [diagonal_sub]
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro h
  have := (h i)
  simp at this

/-- The functional calculus of a real diagonal matrix acts entrywise. -/
lemma cfc_diagonal_real (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun j => (d j : ℂ))) = diagonal (fun j => (f (d j) : ℂ)) := by
  set D : Matrix ι ι ℂ := diagonal (fun j => (d j : ℂ)) with hDdef
  have hD : IsSelfAdjoint D := by
    rw [hDdef, IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext j; simp
  let φ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun g => diagonal (fun j => ((g ⟨d j, mem_spectrum_diagonal d j⟩ : ℝ) : ℂ))
      map_one' := by simp
      map_mul' := fun f g => by simp [diagonal_mul_diagonal]
      map_zero' := by simp
      map_add' := fun f g => by simp [diagonal_add]
      commutes' := fun r => by
        simp [Matrix.algebraMap_eq_diagonal]
      map_star' := fun g => by
        simp [star_eq_conjTranspose, diagonal_conjTranspose] }
  have hφc : Continuous φ := by
    change Continuous fun g : C(spectrum ℝ D, ℝ) =>
      diagonal (fun j => ((g ⟨d j, mem_spectrum_diagonal d j⟩ : ℝ) : ℂ))
    fun_prop
  have hφid : φ (ContinuousMap.restrict (spectrum ℝ D) (ContinuousMap.id ℝ)) = D := rfl
  have hcfc := cfcHom_eq_of_continuous_of_map_id hD φ hφc hφid
  rw [cfc_apply f D hD (Matrix.finite_real_spectrum.continuousOn _), hcfc]
  rfl

/-- The functional calculus commutes with unitary conjugation. -/
lemma cfc_unitary_conj (U : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ)
    (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    cfc f (U * A * star U) = U * cfc f A * star U := by
  set φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) ⟨U, hU⟩ with hφ
  have hφapp : ∀ X, φ X = U * X * star U := fun X => by
    rw [hφ, Unitary.conjStarAlgAut_apply]
  have hφc : Continuous φ := by
    have : (φ : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun X => U * X * star U := funext hφapp
    rw [this]; fun_prop
  have hφA : IsSelfAdjoint (φ A) := by
    rw [hφapp, IsSelfAdjoint, star_mul, star_mul, star_star, hA.star_eq, Matrix.mul_assoc]
  have := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) φ f A
    (Matrix.finite_real_spectrum.continuousOn _) hφc hA hφA
  rw [hφapp, hφapp] at this
  exact this.symm

section prodOps
variable {H : Type*} [Fintype H] [DecidableEq H]

lemma prodOp_apply {n : ℕ} (A : Fin n → Matrix H H ℂ) (j k : Fin n → H) :
    prodOp A j k = ∏ i, A i (j i) (k i) := rfl

lemma prodOp_mul {n : ℕ} (A B : Fin n → Matrix H H ℂ) :
    prodOp (fun i => A i * B i) = prodOp A * prodOp B := by
  ext j k
  simp only [prodOp_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

lemma prodOp_conjTranspose {n : ℕ} (A : Fin n → Matrix H H ℂ) :
    (prodOp A)ᴴ = prodOp (fun i => (A i)ᴴ) := by
  ext j k
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

lemma prodOp_diagonal {n : ℕ} (a : Fin n → H → ℂ) :
    prodOp (fun i => diagonal (a i)) = diagonal (fun j => ∏ i, a i (j i)) := by
  ext j k
  simp only [prodOp_apply, diagonal_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg hjk]
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := Function.ne_iff.mp hjk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma prodOp_one {n : ℕ} : prodOp (fun _ : Fin n => (1 : Matrix H H ℂ)) = 1 := by
  have := prodOp_diagonal (n := n) (fun _ (_ : H) => (1 : ℂ))
  simp only [diagonal_one, Finset.prod_const_one] at this
  rw [this]

lemma trace_prodOp {n : ℕ} (A : Fin n → Matrix H H ℂ) :
    (prodOp A).trace = ∏ i, (A i).trace := by
  simp only [trace, diag, prodOp_apply]
  rw [Fintype.prod_sum]

lemma prodOp_posSemidef {n : ℕ} (A : Fin n → Matrix H H ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (prodOp A).PosSemidef := by
  open scoped MatrixOrder in
  have key : ∀ i, ∃ B : Matrix H H ℂ, A i = star B * B := fun i =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  choose B hB using key
  have : prodOp A = (prodOp B)ᴴ * prodOp B := by
    rw [prodOp_conjTranspose, ← prodOp_mul]
    congr 1; funext i; rw [hB i]; rfl
  rw [this]; exact posSemidef_conjTranspose_mul_self _




/-- If two strings give the same phase for every choice of single-letter phases, every
letter occurs equally often in both, so all multiplicative functions agree. -/
lemma tensorPow_mul {n : ℕ} (A B : Matrix H H ℂ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := prodOp_mul _ _

lemma tensorPow_conjTranspose {n : ℕ} (A : Matrix H H ℂ) :
    (tensorPow A n)ᴴ = tensorPow Aᴴ n := prodOp_conjTranspose _

lemma tensorPow_one {n : ℕ} : tensorPow (1 : Matrix H H ℂ) n = 1 := prodOp_one

lemma tensorPow_diagonal {n : ℕ} (a : H → ℂ) :
    tensorPow (diagonal a) n = diagonal (fun j : Fin n → H => ∏ i, a (j i)) :=
  prodOp_diagonal _


end prodOps

/-- Real powers of a tensor product of positive definite matrices. -/
lemma mpow_prodOp {H : Type*} [Fintype H] [DecidableEq H] {n : ℕ} (Z : Fin n → Matrix H H ℂ)
    (hZ : ∀ i, (Z i).PosDef) (t : ℝ) :
    mpow (prodOp Z) t = prodOp (fun i => mpow (Z i) t) := by
  have hH : ∀ i, (Z i).IsHermitian := fun i => (hZ i).isHermitian
  set V : Fin n → Matrix H H ℂ := fun i => ((hH i).eigenvectorUnitary : Matrix H H ℂ) with hVdef
  have hVmem : ∀ i, V i ∈ unitary (Matrix H H ℂ) := fun i => ((hH i).eigenvectorUnitary).2
  set d : Fin n → H → ℝ := fun i => (hH i).eigenvalues with hddef
  have hd0 : ∀ i j, 0 ≤ d i j := fun i j => le_of_lt ((hZ i).eigenvalues_pos j)
  have hZV : ∀ i, Z i = V i * diagonal (fun j => (d i j : ℂ)) * star (V i) := by
    intro i
    conv_lhs => rw [(hH i).spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hDsa : ∀ i, IsSelfAdjoint (diagonal (fun j => (d i j : ℂ))) := by
    intro i
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext j; simp
  -- each factor
  have hfac : ∀ i, mpow (Z i) t =
      V i * diagonal (fun j => (((d i j) ^ t : ℝ) : ℂ)) * star (V i) := by
    intro i
    unfold mpow
    rw [hZV i, cfc_unitary_conj _ (hVmem i) _ (hDsa i), cfc_diagonal_real]
  -- the tensor product
  set W : Matrix (Fin n → H) (Fin n → H) ℂ := prodOp V with hWdef
  have hWs : star W = prodOp (fun i => star (V i)) := by
    rw [hWdef, star_eq_conjTranspose, prodOp_conjTranspose]
    rfl
  have hWmem : W ∈ unitary (Matrix (Fin n → H) (Fin n → H) ℂ) := by
    rw [Unitary.mem_iff, hWs, hWdef, ← prodOp_mul, ← prodOp_mul]
    constructor
    · have : (fun i => star (V i) * V i) = fun _ => (1 : Matrix H H ℂ) :=
        funext fun i => Unitary.star_mul_self_of_mem (hVmem i)
      rw [this, prodOp_one]
    · have : (fun i => V i * star (V i)) = fun _ => (1 : Matrix H H ℂ) :=
        funext fun i => Unitary.mul_star_self_of_mem (hVmem i)
      rw [this, prodOp_one]
  have hprod : prodOp Z = W * diagonal (fun j : Fin n → H => ((∏ i, d i (j i) : ℝ) : ℂ)) * star W := by
    have : Z = fun i => V i * diagonal (fun j => (d i j : ℂ)) * star (V i) := funext hZV
    rw [this, prodOp_mul, prodOp_mul, prodOp_diagonal, hWs, hWdef]
    congr 2
    funext j
    push_cast
    rfl
  have hDsa' : IsSelfAdjoint (diagonal (fun j : Fin n → H => ((∏ i, d i (j i) : ℝ) : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext j; simp
  unfold mpow
  rw [hprod, cfc_unitary_conj _ hWmem _ hDsa', cfc_diagonal_real]
  have : (fun i => cfc (fun x : ℝ => x ^ t) (Z i)) =
      fun i => V i * diagonal (fun j => (((d i j) ^ t : ℝ) : ℂ)) * star (V i) := funext hfac
  rw [this, prodOp_mul, prodOp_mul, prodOp_diagonal, ← hWdef, ← hWs]
  have hdiag : diagonal (fun j : Fin n → H => (((∏ i, d i (j i)) ^ t : ℝ) : ℂ)) =
      diagonal (fun j : Fin n → H => ∏ i, (((d i (j i)) ^ t : ℝ) : ℂ)) := by
    congr 1
    funext j
    rw [← Real.finsetProd_rpow _ _ (fun i _ => hd0 i (j i))]
    push_cast
    rfl
  rw [hdiag]

lemma spectrum_nonneg_of_psd {H : Type*} [Fintype H] [DecidableEq H] {A : Matrix H H ℂ}
    (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma mpow_smul_real {H : Type*} [Fintype H] [DecidableEq H] (c : ℝ) (hc : 0 ≤ c)
    (A : Matrix H H ℂ) (hA : A.PosSemidef) (t : ℝ) :
    mpow ((c : ℂ) • A) t = ((c ^ t : ℝ) : ℂ) • mpow A t := by
  unfold mpow
  have h1 : ((c : ℂ) • A) = c • A := by rw [Complex.coe_smul]
  rw [h1, ← cfc_comp_smul c (fun x : ℝ => x ^ t) A
    (Set.Finite.continuousOn (Matrix.finite_real_spectrum.image _) _) hA.isHermitian.isSelfAdjoint]
  rw [cfc_congr (g := fun x : ℝ => c ^ t * x ^ t) (fun x hx => by
    simp only [smul_eq_mul]
    exact Real.mul_rpow hc (spectrum_nonneg_of_psd hA x hx))]
  rw [cfc_const_mul _ _ _ (Matrix.finite_real_spectrum.continuousOn _), Complex.coe_smul]

lemma mpow_psd {H : Type*} [Fintype H] [DecidableEq H] {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (t : ℝ) : (mpow A t).PosSemidef := by
  open scoped MatrixOrder in
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold mpow
  exact cfc_nonneg fun x hx => Real.rpow_nonneg (spectrum_nonneg_of_psd hA x hx) t

lemma trace_mul_psd_nonneg {H : Type*} [Fintype H] [DecidableEq H] {A B : Matrix H H ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h1 : (star C * C * B).trace = (C * B * Cᴴ).trace := by
    rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1]
  exact (hB.mul_mul_conjTranspose_same C).trace_nonneg

lemma trace_mul_psd_eq {H : Type*} [Fintype H] [DecidableEq H] {A B : Matrix H H ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace = (((A * B).trace.re : ℝ) : ℂ) := by
  have h := Complex.nonneg_iff.mp (trace_mul_psd_nonneg hA hB)
  apply Complex.ext
  · simp
  · simp [h.2]

lemma eig_le_of_le {H : Type*} [Fintype H] [DecidableEq H] {A : Matrix H H ℂ}
    (hA : A.IsHermitian) (c : ℝ) (h : ((c : ℂ) • (1 : Matrix H H ℂ) - A).PosSemidef) (i : H) :
    hA.eigenvalues i ≤ c := by
  set v := (hA.eigenvectorBasis i).ofLp with hv
  have hvv : star v ⬝ᵥ v = 1 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hA.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, (hA.eigenvectorBasis.orthonormal).1 i] at h1
    rw [dotProduct_comm]
    simpa using h1
  have h2 := h.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    hv, hA.mulVec_eigenvectorBasis, ← hv, dotProduct_smul, hvv] at h2
  have h3 := (Complex.nonneg_iff.mp h2).1
  simp at h3
  linarith

/-- A tensor power of `0 ≤ A ≤ c` is at most `c^n`. -/
lemma tensorPow_le {H : Type*} [Fintype H] [DecidableEq H] {n : ℕ} {A : Matrix H H ℂ}
    (hA : A.PosSemidef) (c : ℝ) (h : ((c : ℂ) • (1 : Matrix H H ℂ) - A).PosSemidef) :
    (((c ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → H) (Fin n → H) ℂ) - tensorPow A n).PosSemidef := by
  have hH := hA.isHermitian
  set V : Matrix H H ℂ := (hH.eigenvectorUnitary : Matrix H H ℂ)
  have hVmem : V ∈ unitary (Matrix H H ℂ) := hH.eigenvectorUnitary.2
  have hAV : A = V * diagonal (fun j => (hH.eigenvalues j : ℂ)) * star V := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  set W := tensorPow V n with hWdef
  have hWs : star W = tensorPow (star V) n := by
    rw [hWdef, star_eq_conjTranspose, tensorPow_conjTranspose, ← star_eq_conjTranspose]
  have hW1 : W * star W = 1 := by
    rw [hWs, hWdef, ← tensorPow_mul, Unitary.mul_star_self_of_mem hVmem, tensorPow_one]
  have hpow : tensorPow A n = W * diagonal (fun j : Fin n → H => ∏ i, (hH.eigenvalues (j i) : ℂ)) *
      star W := by
    conv_lhs => rw [hAV]
    rw [tensorPow_mul, tensorPow_mul, tensorPow_diagonal, hWs]
  have e : ((c ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → H) (Fin n → H) ℂ) - tensorPow A n =
      W * diagonal (fun j : Fin n → H => (((c ^ n - ∏ i, hH.eigenvalues (j i)) : ℝ) : ℂ)) * star W := by
    rw [hpow]
    have : ((c ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → H) (Fin n → H) ℂ) =
        W * (((c ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → H) (Fin n → H) ℂ)) * star W := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW1]
    rw [this, ← Matrix.sub_mul, ← Matrix.mul_sub, smul_one_eq_diagonal, diagonal_sub]
    congr 3
    funext j
    push_cast
    rfl
  rw [e, star_eq_conjTranspose]
  refine (posSemidef_diagonal_iff.mpr fun j => ?_).mul_mul_conjTranspose_same W
  have hle : ∏ i, hH.eigenvalues (j i) ≤ c ^ n := by
    calc ∏ i, hH.eigenvalues (j i) ≤ ∏ _i : Fin n, c :=
          Finset.prod_le_prod (fun i _ => hA.eigenvalues_nonneg _)
            (fun i _ => eig_le_of_le hH c h _)
      _ = c ^ n := by simp
  exact_mod_cast (show (0 : ℝ) ≤ c ^ n - ∏ i, hH.eigenvalues (j i) by linarith)

lemma tensorPow_sum_smul {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {n : ℕ} (P : X → ℝ) (Y : X → Matrix H H ℂ) :
    tensorPow (∑ a, (P a : ℂ) • Y a) n =
      ∑ y : Fin n → X, ((∏ i, P (y i) : ℝ) : ℂ) • opT Y y := by
  ext j k
  simp only [tensorPow, prodOp_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, opT]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  push_cast
  rfl

/-- `∏ᵢ g(xᵢ) = ∏_a g(a)^{|{i : xᵢ = a}|}`. -/
lemma prod_fiber {X M : Type*} [Fintype X] [DecidableEq X] [CommMonoid M] {n : ℕ}
    (x : Fin n → X) (g : X → M) :
    ∏ i, g (x i) = ∏ a, g a ^ (Finset.univ.filter (fun i => x i = a)).card := by
  rw [← Finset.prod_fiberwise Finset.univ x (fun i => g (x i))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]

lemma count_eq_of_mem {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {P : X → ℝ}
    {x y : Fin n → X} (hx : x ∈ typeClass n P) (hy : y ∈ typeClass n P) (a : X) :
    (Finset.univ.filter (fun i => x i = a)).card = (Finset.univ.filter (fun i => y i = a)).card := by
  have hx' : HasType x P := by
    unfold typeClass at hx; simpa using hx
  have hy' : HasType y P := by
    unfold typeClass at hy; simpa using hy
  have := (hx' a).trans (hy' a).symm
  exact_mod_cast this

/-- **Key norm bound** `p_{n,P} ‖T̄_Y‖ ≤ ‖∑ₓ P(x) Yₓ‖ⁿ`. -/
lemma opTbar_norm_le {X : Type*} [Fintype X] [DecidableEq X] {n d : ℕ} (P : X → ℝ)
    (hP : IsNType n P) (Y : X → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ a, (Y a).PosDef)
    (x0 : Fin n → X) (hx0 : x0 ∈ typeClass n P) :
    typeProb n P * opNorm (opTbar n P Y) ≤ opNorm (∑ a, (P a : ℂ) • Y a) ^ n := by
  classical
  set A := ∑ a, (P a : ℂ) • Y a with hAdef
  have hP0 : ∀ a, 0 ≤ P a := hP.1
  have hApsd : A.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun a _ => (hY a).posSemidef.smul ?_
    exact Complex.zero_le_real.mpr (hP0 a)
  have hTpsd : ∀ y : Fin n → X, (opT Y y).PosSemidef :=
    fun y => prodOp_posSemidef _ (fun i => (hY (y i)).posSemidef)
  -- the constant probability of a string of type `P`
  set q : ℝ := ∏ i, P (x0 i) with hq
  have hqy : ∀ y ∈ typeClass n P, ∏ i, P (y i) = q := by
    intro y hy
    rw [hq, prod_fiber y P, prod_fiber x0 P]
    exact Finset.prod_congr rfl fun a _ => by rw [count_eq_of_mem hy hx0 a]
  have hp : typeProb n P = ((typeClass n P).card : ℝ) * q := by
    unfold typeProb
    rw [Finset.sum_congr rfl hqy, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((typeClass n P).card : ℝ) ≠ 0 := by
    have : (typeClass n P).Nonempty := ⟨x0, hx0⟩
    exact_mod_cast this.card_pos.ne'
  -- `p T̄ = q ∑_{T_P} T_Y`
  have hpT : ((typeProb n P : ℝ) : ℂ) • opTbar n P Y =
      ((q : ℝ) : ℂ) • ∑ y ∈ typeClass n P, opT Y y := by
    rw [opTbar, smul_smul, hp]
    congr 1
    have hcardC : ((typeClass n P).card : ℂ) ≠ 0 := by exact_mod_cast hcard
    push_cast
    field_simp
  -- `A^{⊗n} = p T̄ + (PSD remainder)`
  have hrem : (tensorPow A n - ((typeProb n P : ℝ) : ℂ) • opTbar n P Y).PosSemidef := by
    rw [hpT, hAdef, tensorPow_sum_smul, ← Finset.sum_add_sum_compl (typeClass n P)]
    have h1 : ∑ y ∈ typeClass n P, ((∏ i, P (y i) : ℝ) : ℂ) • opT Y y =
        ((q : ℝ) : ℂ) • ∑ y ∈ typeClass n P, opT Y y := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun y hy => by rw [hqy y hy]
    rw [h1, add_sub_cancel_left]
    refine Matrix.posSemidef_sum _ fun y _ => (hTpsd y).smul ?_
    exact Complex.zero_le_real.mpr (Finset.prod_nonneg fun i _ => hP0 _)
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  have hAle : ((opNorm A : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosSemidef := by
    have := IsSelfAdjoint.le_algebraMap_norm_self (a := A) hApsd.isHermitian.isSelfAdjoint
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at this
    exact this
  have htens := tensorPow_le (n := n) hApsd (opNorm A) hAle
  have hsum : (((opNorm A ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) -
      ((typeProb n P : ℝ) : ℂ) • opTbar n P Y).PosSemidef := by
    have := htens.add hrem
    rwa [sub_add_sub_cancel] at this
  have hp0 : 0 ≤ typeProb n P :=
    Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun i _ => hP0 _
  have hpT0 : (((typeProb n P : ℝ) : ℂ) • opTbar n P Y).PosSemidef := by
    rw [hpT]
    refine (Matrix.posSemidef_sum _ fun y _ => hTpsd y).smul ?_
    exact Complex.zero_le_real.mpr (Finset.prod_nonneg fun i _ => hP0 _)
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  have key : ‖((typeProb n P : ℝ) : ℂ) • opTbar n P Y‖ ≤ ‖A‖ ^ n := by
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hpT0.nonneg, Matrix.le_iff,
      Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    exact hsum
  open scoped Matrix.Norms.L2Operator in
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp0] at key
  exact key

lemma ereal_exp_pow (s : ℝ) (hs : 0 < s) (n : ℕ) (I : EReal) :
    EReal.exp (-((s : ℝ) : EReal) * I) ^ n = EReal.exp (-(((n : ℝ) * s : ℝ) : EReal) * I) := by
  induction I using EReal.rec with
  | bot =>
    rw [← EReal.coe_neg, EReal.coe_mul_bot_of_neg (by linarith), EReal.exp_top]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [← EReal.coe_neg, EReal.coe_mul_bot_of_neg (by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith), EReal.exp_top, ENNReal.top_pow hn.ne']
  | top =>
    rw [← EReal.coe_neg, EReal.coe_mul_top_of_neg (by linarith), EReal.exp_bot]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [← EReal.coe_neg, EReal.coe_mul_top_of_neg (by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith), EReal.exp_bot, zero_pow hn.ne']
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe,
      EReal.exp_coe, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring

end UnivCQAux39S

open UnivCQAux39S

theorem solution {X : Type*} [Fintype X] [DecidableEq X] (d n : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsNType n P) (α : ℝ) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (ε : ℝ)
    (Y : X → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ x, (Y x).PosDef)
    (hC39 : ENNReal.ofReal ((∏ x, retr (W x * mpow (Y x) (-((1 - α) / α))) ^ P x) *
        opNorm (∑ x, (P x : ℂ) • Y x) ^ ((1 - α) / α)) ≤
      ENNReal.ofReal (Real.exp ε) * EReal.exp (-(((1 - α) / α : ℝ) : EReal) * augMeasured α P W)) :
    ∀ x ∈ typeClass n P,
      ENNReal.ofReal (retr (chanOut W x * mpow (opThat n P Y x) (-((1 - α) / α)))) ≤
        ENNReal.ofReal (typeProb n P ^ (-((1 - α) / α)) * Real.exp (n * ε)) *
          EReal.exp (-((n * ((1 - α) / α) : ℝ) : EReal) * augMeasured α P W) := by
  intro x hx
  classical
  set s : ℝ := (1 - α) / α with hs
  have hαpos : 0 < α := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hαpos
  set A := ∑ a, (P a : ℂ) • Y a with hAdef
  set I := augMeasured α P W with hIdef
  set t : X → ℝ := fun a => retr (W a * mpow (Y a) (-s)) with htdef
  have ht0 : ∀ a, 0 ≤ t a := fun a =>
    (Complex.nonneg_iff.mp (trace_mul_psd_nonneg (hW a).1 (mpow_psd (hY a).posSemidef _))).1
  have htr : ∀ a, (W a * mpow (Y a) (-s)).trace = ((t a : ℝ) : ℂ) :=
    fun a => trace_mul_psd_eq (hW a).1 (mpow_psd (hY a).posSemidef _)
  set Tb := opTbar n P Y with hTb
  set c : ℝ := 1 / opNorm Tb with hc
  have hTbn : 0 ≤ opNorm Tb := norm_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hTpsd : (opT Y x).PosSemidef := prodOp_posSemidef _ (fun i => (hY (x i)).posSemidef)
  -- the type of `x`
  have hxT : HasType x P := by
    unfold typeClass at hx; simpa using hx
  set k : X → ℕ := fun a => (Finset.univ.filter (fun i => x i = a)).card with hk
  have hkP : ∀ a, (k a : ℝ) = n * P a := fun a => hxT a
  -- Step 1: the left-hand side
  have hLHS : retr (chanOut W x * mpow (opThat n P Y x) (-s)) =
      opNorm Tb ^ s * ∏ a, t a ^ k a := by
    have hT : opThat n P Y x = ((c : ℝ) : ℂ) • opT Y x := rfl
    rw [hT, mpow_smul_real c hc0 _ hTpsd, opT, mpow_prodOp _ (fun i => hY (x i)),
      Matrix.mul_smul]
    have hprod : chanOut W x * prodOp (fun i => mpow (Y (x i)) (-s)) =
        prodOp (fun i => W (x i) * mpow (Y (x i)) (-s)) := (prodOp_mul _ _).symm
    rw [hprod]
    unfold retr
    rw [Matrix.trace_smul, trace_prodOp]
    simp only [htr]
    rw [← Complex.ofReal_prod, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    · rw [hc, one_div, Real.rpow_neg (inv_nonneg.mpr hTbn), Real.inv_rpow hTbn, inv_inv]
    · exact prod_fiber x t
  -- Step 2: `p > 0` and the norm bound
  have hn1 : ∀ i : Fin n, 0 < P (x i) := by
    intro i
    have h1 : 1 ≤ k (x i) := Finset.card_pos.mpr ⟨i, by simp⟩
    have h2 : (1 : ℝ) ≤ n * P (x i) := by rw [← hkP]; exact_mod_cast h1
    have hn : (0 : ℝ) < n := by
      have : 0 < n := Fin.pos i
      exact_mod_cast this
    by_contra hneg
    have hle : P (x i) ≤ 0 := le_of_not_gt hneg
    nlinarith
  have hpos : 0 < typeProb n P := by
    unfold typeProb
    exact Finset.sum_pos (fun y hy => by
        have hqy : ∏ i, P (y i) = ∏ i, P (x i) := by
          rw [prod_fiber y P, prod_fiber x P]
          exact Finset.prod_congr rfl fun a _ => by rw [count_eq_of_mem hy hx a]
        rw [hqy]; exact Finset.prod_pos fun i _ => hn1 i) ⟨x, hx⟩
  have hnorm := opTbar_norm_le P hP Y hY x hx
  have hTb_le : opNorm Tb ≤ opNorm A ^ n / typeProb n P := by
    rw [le_div_iff₀ hpos, mul_comm]; exact hnorm
  -- Step 3: the real inequality `LHS ≤ p^{-s} Q^n`
  set Q : ℝ := (∏ a, t a ^ P a) * opNorm A ^ s with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (ht0 a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hA0 : 0 ≤ opNorm A := norm_nonneg _
  have hprodk : ∏ a, t a ^ k a = (∏ a, t a ^ P a) ^ n := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_natCast (t a ^ P a), ← Real.rpow_mul (ht0 a), ← Real.rpow_natCast, hkP,
      mul_comm]
  have hreal : retr (chanOut W x * mpow (opThat n P Y x) (-s)) ≤
      typeProb n P ^ (-s) * Q ^ n := by
    rw [hLHS, hprodk]
    have h1 : opNorm Tb ^ s ≤ (opNorm A ^ n / typeProb n P) ^ s :=
      Real.rpow_le_rpow hTbn hTb_le hs0.le
    have h2 : (opNorm A ^ n / typeProb n P) ^ s = typeProb n P ^ (-s) * (opNorm A ^ s) ^ n := by
      rw [Real.div_rpow (pow_nonneg hA0 _) hpos.le, Real.rpow_neg hpos.le,
        ← Real.rpow_pow_comm hA0, div_eq_mul_inv, mul_comm]
    calc opNorm Tb ^ s * (∏ a, t a ^ P a) ^ n
        ≤ (opNorm A ^ n / typeProb n P) ^ s * (∏ a, t a ^ P a) ^ n :=
          mul_le_mul_of_nonneg_right h1
            (pow_nonneg (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (ht0 a) _) _)
      _ = typeProb n P ^ (-s) * Q ^ n := by rw [h2, hQ, mul_pow]; ring
  -- Step 4: pass to `[0, ∞]`
  have hps : 0 ≤ typeProb n P ^ (-s) := Real.rpow_nonneg hpos.le _
  calc ENNReal.ofReal (retr (chanOut W x * mpow (opThat n P Y x) (-s)))
      ≤ ENNReal.ofReal (typeProb n P ^ (-s) * Q ^ n) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (typeProb n P ^ (-s)) * ENNReal.ofReal Q ^ n := by
        rw [ENNReal.ofReal_mul hps, ENNReal.ofReal_pow hQ0]
    _ ≤ ENNReal.ofReal (typeProb n P ^ (-s)) *
          (ENNReal.ofReal (Real.exp ε) * EReal.exp (-((s : ℝ) : EReal) * I)) ^ n := by
        gcongr
    _ = ENNReal.ofReal (typeProb n P ^ (-s) * Real.exp (n * ε)) *
          EReal.exp (-(((n : ℝ) * s : ℝ) : EReal) * I) := by
        rw [mul_pow, ← ereal_exp_pow s hs0 n I, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← Real.exp_nat_mul, ENNReal.ofReal_mul hps]
        ring
