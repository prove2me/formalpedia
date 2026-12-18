-- Prove2me | solution 1 for QChanStein.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T08:43:19.788457+00:00
-- url     : https://prove2.me/submissions/585b96a8-62e5-4927-b45a-860e0e9fbd03

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein RegChannelRenyi

noncomputable section

section
open scoped Matrix.Norms.L2Operator CStarAlgebra NNReal CFC MatrixOrder

private lemma mem_spectrum_diagonal_real {d : Type} [Fintype d] [DecidableEq d] (D : d → ℝ) (i : d) :
    D i ∈ spectrum ℝ (diagonal (fun j => (D j : ℂ))) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hsub : (D i : ℝ) • (1 : Matrix d d ℂ) - diagonal (fun j => (D j : ℂ)) =
      diagonal (fun j => (D i - D j : ℂ)) := by
    ext a b
    simp [Matrix.one_apply, diagonal]
    split_ifs <;> simp
  rw [hsub, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  simp

private lemma cfc_diagonal_real {d : Type} [Fintype d] [DecidableEq d] (D : d → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => (D i : ℂ))) = diagonal (fun i => (f (D i) : ℂ)) := by
  let M : Matrix d d ℂ := diagonal (fun i => (D i : ℂ))
  have hM : IsSelfAdjoint M := by
    change M.IsHermitian
    rw [Matrix.isHermitian_diagonal_iff]; intro i; change star (D i : ℂ) = (D i : ℂ); simp
  let ψ : C(spectrum ℝ M, ℝ) →⋆ₐ[ℝ] Matrix d d ℂ :=
    { toFun := fun g => diagonal (fun i => (g ⟨D i, mem_spectrum_diagonal_real D i⟩ : ℂ))
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := fun g₁ g₂ => by simp [diagonal_mul_diagonal]
      map_zero' := by simp
      map_add' := fun g₁ g₂ => by simp [diagonal_add]
      commutes' := fun r => by
        ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, diagonal]
      map_star' := fun g => by
        change diagonal _ = (diagonal _).conjTranspose
        rw [diagonal_conjTranspose]
        congr 1; ext i; simp }
  have hcont : Continuous ψ := by
    let L : (d → ℝ) →ₗ[ℝ] Matrix d d ℂ :=
      { toFun := fun v => diagonal (fun i => (v i : ℂ))
        map_add' := fun v w => by simp [diagonal_add]
        map_smul' := fun r v => by ext i j; simp [Matrix.smul_apply, diagonal] }
    have hL : Continuous L := L.continuous_of_finiteDimensional
    have hcomp : (ψ : C(spectrum ℝ M, ℝ) → Matrix d d ℂ) =
        fun g => L (fun i => g ⟨D i, mem_spectrum_diagonal_real D i⟩) := rfl
    rw [hcomp]
    refine hL.comp (continuous_pi fun i => ?_)
    fun_prop
  have hid : ψ (.restrict (spectrum ℝ M) (.id ℝ)) = M := by
    ext i j; dsimp [ψ]
  have hhom : cfcHom hM = ψ := cfcHom_eq_of_continuous_of_map_id hM ψ hcont hid
  have hcont_f : ContinuousOn f (spectrum ℝ M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  rw [cfc_apply f M hM hcont_f, hhom]
  rfl

private lemma cfc_conj_unitary {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (D : d → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix d d ℂ) * diagonal (fun i => (D i : ℂ)) * (U : Matrix d d ℂ)ᴴ) =
      (U : Matrix d d ℂ) * diagonal (fun i => (f (D i) : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
  let M : Matrix d d ℂ := diagonal (fun i => (D i : ℂ))
  have hM : IsSelfAdjoint M := by
    change M.IsHermitian
    rw [Matrix.isHermitian_diagonal_iff]; intro i; change star (D i : ℂ) = (D i : ℂ); simp
  have hUU1 : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hUU2 : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  let φ : Matrix d d ℂ →⋆ₐ[ℝ] Matrix d d ℂ :=
    { toFun := fun X => (U : Matrix d d ℂ) * X * (U : Matrix d d ℂ)ᴴ
      map_one' := by simp [hUU1]
      map_mul' := fun X Y => by
        calc (U : Matrix d d ℂ) * (X * Y) * (U : Matrix d d ℂ)ᴴ
          _ = (U : Matrix d d ℂ) * (X * 1 * Y) * (U : Matrix d d ℂ)ᴴ := by simp
          _ = (U : Matrix d d ℂ) * (X * ((U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) * Y) * (U : Matrix d d ℂ)ᴴ := by
              rw [hUU2]
          _ = _ := by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r => by
        simp [Algebra.algebraMap_eq_smul_one, hUU1]
      map_star' := fun X => by
        change (U : Matrix d d ℂ) * Xᴴ * (U : Matrix d d ℂ)ᴴ = ((U : Matrix d d ℂ) * X * (U : Matrix d d ℂ)ᴴ)ᴴ
        simp [Matrix.mul_assoc] }
  have hcont : Continuous φ := by
    change Continuous (fun X : Matrix d d ℂ => (U : Matrix d d ℂ) * X * (U : Matrix d d ℂ)ᴴ)
    fun_prop
  have hcont_f : ContinuousOn f (spectrum ℝ M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  have hφM : IsSelfAdjoint (φ M) := by
    change star (φ M) = φ M
    rw [← map_star φ M, hM.star_eq]
  have hmap := φ.map_cfc f M hcont_f hcont hM hφM
  dsimp [φ] at hmap
  rw [← hmap, cfc_diagonal_real]

private lemma mpow_eq_nnrpow {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) {s : ℝ≥0} (hs : 0 < s) :
    mpow A (s : ℝ) = CFC.nnrpow A s := by
  have ha : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  rw [CFC.nnrpow_eq_pow, CFC.nnrpow_eq_rpow hs, CFC.rpow_eq_cfc_real ha]
  rfl

private lemma mpow_add_smul_tendsto {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => mpow (A + ε • 1) s) (𝓝[>] 0) (𝓝 (mpow A s)) := by
  let U : Matrix.unitaryGroup d ℂ := hA.1.eigenvectorUnitary
  let e := hA.1.eigenvalues
  have hspec : A = (U : Matrix d d ℂ) * diagonal (fun i => (e i : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.1.spectral_theorem
  have hshift : ∀ ε : ℝ, A + ε • 1 =
      (U : Matrix d d ℂ) * diagonal (fun i => ((e i + ε : ℝ) : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
    intro ε
    have hUU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have h1 : ε • (1 : Matrix d d ℂ) = (U : Matrix d d ℂ) * (ε • 1) * (U : Matrix d d ℂ)ᴴ := by
      simp [hUU]
    calc A + ε • 1
      _ = (U : Matrix d d ℂ) * diagonal (fun i => (e i : ℂ)) * (U : Matrix d d ℂ)ᴴ +
          (U : Matrix d d ℂ) * (ε • 1) * (U : Matrix d d ℂ)ᴴ := by rw [← hspec, ← h1]
      _ = (U : Matrix d d ℂ) * (diagonal (fun i => (e i : ℂ)) + ε • 1) * (U : Matrix d d ℂ)ᴴ := by
          simp [Matrix.mul_add, Matrix.add_mul]
      _ = (U : Matrix d d ℂ) * diagonal (fun i => ((e i + ε : ℝ) : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
          congr 2; ext i j; simp [Matrix.one_apply, diagonal]; split_ifs <;> simp
  have heq : (fun ε : ℝ => mpow (A + ε • 1) s) =
      fun ε => (U : Matrix d d ℂ) * diagonal (fun i => (((e i + ε) ^ s : ℝ) : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
    ext ε
    unfold mpow
    rw [hshift ε, cfc_conj_unitary]
  have hlim : mpow A s =
      (U : Matrix d d ℂ) * diagonal (fun i => (((e i) ^ s : ℝ) : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
    unfold mpow
    conv_lhs => rw [hspec]
    rw [cfc_conj_unitary]
  rw [heq, hlim]
  let L : (d → ℝ) →ₗ[ℝ] Matrix d d ℂ :=
    { toFun := fun v => diagonal (fun i => (v i : ℂ))
      map_add' := fun v w => by simp [diagonal_add]
      map_smul' := fun r v => by ext i j; simp [Matrix.smul_apply, diagonal] }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hvec : Tendsto (fun ε : ℝ => fun i : d => (e i + ε) ^ s) (𝓝[>] 0) (𝓝 (fun i : d => (e i) ^ s)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hcont : ContinuousAt (fun x : ℝ => x ^ s) (e i + 0) :=
      (Real.continuous_rpow_const hs.le).continuousAt
    have hadd : Tendsto (fun ε : ℝ => e i + ε) (𝓝[>] 0) (𝓝 (e i + 0)) :=
      tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [Function.comp_def] using hcont.tendsto.comp hadd
  have hdiag : Tendsto (fun ε : ℝ => diagonal (fun i => (((e i + ε) ^ s : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (diagonal (fun i => (((e i) ^ s : ℝ) : ℂ)))) :=
    hL.continuousAt.tendsto.comp hvec
  exact (tendsto_const_nhds.mul hdiag).mul tendsto_const_nhds

private lemma mpow_eq_conj {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (D : d → ℝ) (r : ℝ) :
    mpow ((U : Matrix d d ℂ) * diagonal (fun i => (D i : ℂ)) * (U : Matrix d d ℂ)ᴴ) r =
      (U : Matrix d d ℂ) * diagonal (fun i => ((D i ^ r : ℝ) : ℂ)) * (U : Matrix d d ℂ)ᴴ :=
  cfc_conj_unitary U D (fun x => x ^ r)

private lemma unitary_mul_conjTranspose {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma unitary_conjTranspose_mul {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma posSemidef_spectral {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    A = (hA.1.eigenvectorUnitary : Matrix d d ℂ) *
        diagonal (fun i => (hA.1.eigenvalues i : ℂ)) *
        (hA.1.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.1.spectral_theorem

private lemma conj_unitary_mul {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (f g : d → ℂ) :
    ((U : Matrix d d ℂ) * diagonal f * (U : Matrix d d ℂ)ᴴ) *
        ((U : Matrix d d ℂ) * diagonal g * (U : Matrix d d ℂ)ᴴ) =
      (U : Matrix d d ℂ) * diagonal (fun i => f i * g i) * (U : Matrix d d ℂ)ᴴ := by
  calc (U : Matrix d d ℂ) * diagonal f * (U : Matrix d d ℂ)ᴴ *
        ((U : Matrix d d ℂ) * diagonal g * (U : Matrix d d ℂ)ᴴ)
    _ = (U : Matrix d d ℂ) * (diagonal f * ((U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) * diagonal g) * (U : Matrix d d ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix d d ℂ) * (diagonal f * diagonal g) * (U : Matrix d d ℂ)ᴴ := by
        rw [unitary_conjTranspose_mul U, Matrix.mul_one]
    _ = _ := by rw [diagonal_mul_diagonal]

private lemma conj_unitary_smul {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (c : ℝ) (f : d → ℂ) :
    c • ((U : Matrix d d ℂ) * diagonal f * (U : Matrix d d ℂ)ᴴ) =
      (U : Matrix d d ℂ) * diagonal (fun i => (c : ℂ) * f i) * (U : Matrix d d ℂ)ᴴ := by
  have h1 : c • ((U : Matrix d d ℂ) * diagonal f * (U : Matrix d d ℂ)ᴴ) =
      (U : Matrix d d ℂ) * (c • diagonal f) * (U : Matrix d d ℂ)ᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [h1]
  congr 2; ext i j; simp [diagonal]

private lemma conj_unitary_one {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    (U : Matrix d d ℂ) * diagonal (fun _ => (1 : ℂ)) * (U : Matrix d d ℂ)ᴴ = 1 := by
  have hd : diagonal (fun _ : d => (1 : ℂ)) = 1 := by
    ext i j; simp [diagonal, Matrix.one_apply]
  rw [hd, Matrix.mul_one, unitary_mul_conjTranspose]

private lemma conj_unitary_isHermitian {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (f : d → ℝ) :
    ((U : Matrix d d ℂ) * diagonal (fun i => (f i : ℂ)) * (U : Matrix d d ℂ)ᴴ).IsHermitian := by
  have hd : (diagonal (fun i => (f i : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro i; change star (f i : ℂ) = _; simp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd.eq, Matrix.mul_assoc]

private lemma re_dotProduct_star_self {d : Type} [Fintype d] (w : d → ℂ) :
    (star w ⬝ᵥ w).re = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (star (w i) * w i).re = ‖w i‖ ^ 2
  have h1 : (star (w i) * w i).re = (w i).re ^ 2 + (w i).im ^ 2 := by
    simp [Complex.mul_re, sq]
  have h2 : ‖w i‖ ^ 2 = (w i).re ^ 2 + (w i).im ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
  rw [h1, h2]

private lemma l2_norm_one_le {d : Type} [Fintype d] [DecidableEq d] :
    ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h1 : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (1 : Matrix d d ℂ)) v = v := by
    ext i
    change (Matrix.toLpLin 2 2 (1 : Matrix d d ℂ) v).ofLp i = v.ofLp i
    rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
  rw [h1, one_mul]

private lemma posSemidef_one_sub_mul_of_norm_le {d : Type} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) {C : ℝ} (_hC : 0 ≤ C) (hM : ‖M‖ ≤ C) :
    ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Mᴴ * M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Mᴴ * M).IsHermitian := by
    have h1 : ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    exact h1.sub (Matrix.isHermitian_conjTranspose_mul_self M)
  refine ⟨hHerm, fun x => ?_⟩
  let v : EuclideanSpace ℂ d := WithLp.toLp 2 x
  have hv_norm : ‖Matrix.toEuclideanLin M v‖ ≤ C * ‖v‖ := by
    have hle := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) v
    rw [← Matrix.l2_opNorm_def] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))
  have hsq : ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
  have hLHS : ‖Matrix.toEuclideanLin M v‖ ^ 2 = (star x ⬝ᵥ (Mᴴ * M) *ᵥ x).re := by
    have hto : Matrix.toEuclideanLin M v = WithLp.toLp 2 (M *ᵥ x) := by
      ext i; change (Matrix.toLpLin 2 2 M v).ofLp i = (M *ᵥ x) i; rw [Matrix.toLpLin_apply]
    rw [hto, ← re_dotProduct_star_self (M *ᵥ x)]
    congr 1
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have hRHS : (C * ‖v‖) ^ 2 = (star x ⬝ᵥ ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ)) *ᵥ x).re := by
    rw [mul_pow, ← re_dotProduct_star_self x]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · change 0 ≤ (star x ⬝ᵥ ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Mᴴ * M) *ᵥ x).re
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  · have hstar : star (star x ⬝ᵥ ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Mᴴ * M) *ᵥ x) =
        star x ⬝ᵥ ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Mᴴ * M) *ᵥ x := by
      let H := (C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Mᴴ * M
      change star (star x ⬝ᵥ H *ᵥ x) = star x ⬝ᵥ H *ᵥ x
      calc star (star x ⬝ᵥ H *ᵥ x)
        _ = star (H *ᵥ x) ⬝ᵥ star (star x) := by
            simp only [dotProduct, star_sum, star_mul']
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm]; rfl
        _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by
            rw [star_star, Matrix.vecMul_conjTranspose, star_star]
        _ = star x ⬝ᵥ H *ᵥ x := by
            rw [hHerm.eq, ← Matrix.dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp hstar

private lemma norm_le_of_posSemidef_sub {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) {C : ℝ} (hC : 0 ≤ C)
    (hsub : (C • (1 : Matrix d d ℂ) - H).PosSemidef) : ‖H‖ ≤ C := by
  have ha : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH
  have hab : H ≤ C • (1 : Matrix d d ℂ) := Matrix.le_iff.mpr hsub
  calc ‖H‖ ≤ ‖C • (1 : Matrix d d ℂ)‖ := CStarAlgebra.norm_le_norm_of_nonneg_of_le ha hab
    _ ≤ C * ‖(1 : Matrix d d ℂ)‖ := by rw [norm_smul, Real.norm_of_nonneg hC]
    _ ≤ C := mul_le_of_le_one_right hC l2_norm_one_le

private lemma mpow_posSemidef {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (r : ℝ) : (mpow A r).PosSemidef := by
  rw [posSemidef_spectral hA, mpow_eq_conj]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (Real.rpow_nonneg (hA.eigenvalues_nonneg i) r)

private lemma cordes_ineq {d : Type} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖mpow X s * mpow Y s‖ ≤ ‖X * Y‖ ^ s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hm1 : ∀ {A : Matrix d d ℂ}, A.PosSemidef → mpow A 0 = 1 := by
      intro A hA
      unfold mpow
      simp only [Real.rpow_zero]
      have hsa : IsSelfAdjoint A := hA.1.eq
      exact cfc_one ℝ A
    rw [hm1 hX, hm1 hY, Matrix.mul_one, Real.rpow_zero]
    exact l2_norm_one_le
  by_cases hne : IsEmpty d
  · have h0 : mpow X s * mpow Y s = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact Real.rpow_nonneg (norm_nonneg _) s
  rw [not_isEmpty_iff] at hne
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      ‖mpow (X + ε • 1) s * mpow (Y + ε • 1) s‖ ≤ ‖(X + ε • 1) * (Y + ε • 1)‖ ^ s := by
    intro ε hε
    let UX := hX.1.eigenvectorUnitary
    let eX := hX.1.eigenvalues
    let UY := hY.1.eigenvectorUnitary
    let eY := hY.1.eigenvalues
    have hXε_eq : X + ε • 1 =
        (UX : Matrix d d ℂ) * diagonal (fun i => ((eX i + ε : ℝ) : ℂ)) * (UX : Matrix d d ℂ)ᴴ := by
      have h1 : ε • (1 : Matrix d d ℂ) =
          (UX : Matrix d d ℂ) * diagonal (fun _ => (ε : ℂ)) * (UX : Matrix d d ℂ)ᴴ := by
        have h0 := (congrArg (ε • ·) (conj_unitary_one UX).symm).trans
          (conj_unitary_smul UX ε (fun _ => (1 : ℂ)))
        simpa only [mul_one] using h0
      rw [posSemidef_spectral hX, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      congr 3; ext i; change (eX i : ℂ) + (ε : ℂ) = _; push_cast; rfl
    have hYε_eq : Y + ε • 1 =
        (UY : Matrix d d ℂ) * diagonal (fun i => ((eY i + ε : ℝ) : ℂ)) * (UY : Matrix d d ℂ)ᴴ := by
      have h1 : ε • (1 : Matrix d d ℂ) =
          (UY : Matrix d d ℂ) * diagonal (fun _ => (ε : ℂ)) * (UY : Matrix d d ℂ)ᴴ := by
        have h0 := (congrArg (ε • ·) (conj_unitary_one UY).symm).trans
          (conj_unitary_smul UY ε (fun _ => (1 : ℂ)))
        simpa only [mul_one] using h0
      rw [posSemidef_spectral hY, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      congr 3; ext i; change (eY i : ℂ) + (ε : ℂ) = _; push_cast; rfl
    have heX_pos : ∀ i, 0 < eX i + ε := fun i => add_pos_of_nonneg_of_pos (hX.eigenvalues_nonneg i) hε
    have heY_pos : ∀ i, 0 < eY i + ε := fun i => add_pos_of_nonneg_of_pos (hY.eigenvalues_nonneg i) hε
    let Xε := X + ε • (1 : Matrix d d ℂ)
    let Yε := Y + ε • (1 : Matrix d d ℂ)
    let C : ℝ := ‖Xε * Yε‖
    have hC_nn : 0 ≤ C := norm_nonneg _
    have hXε_psd : Xε.PosSemidef := hX.add (Matrix.PosSemidef.one.smul hε.le)
    have hYε_psd : Yε.PosSemidef := hY.add (Matrix.PosSemidef.one.smul hε.le)
    have hbound1 : ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Yε * (Xε * Xε) * Yε).PosSemidef := by
      have hb := posSemidef_one_sub_mul_of_norm_le (Xε * Yε) hC_nn le_rfl
      have hc : (Xε * Yε)ᴴ * (Xε * Yε) = Yε * (Xε * Xε) * Yε := by
        rw [Matrix.conjTranspose_mul, hXε_psd.1.eq, hYε_psd.1.eq]
        simp only [Matrix.mul_assoc]
      rwa [hc] at hb
    let B1 := mpow Yε (-1)
    have hB1_eq : B1 = (UY : Matrix d d ℂ) * diagonal (fun i => (((eY i + ε) ^ (-1 : ℝ) : ℝ) : ℂ)) * (UY : Matrix d d ℂ)ᴴ := by
      dsimp [B1, Yε]; rw [hYε_eq, mpow_eq_conj]
    have hB1_herm : B1.IsHermitian := by
      rw [hB1_eq]; exact conj_unitary_isHermitian UY _
    have hB1_mul_Y : B1 * Yε = 1 := by
      rw [hB1_eq, show Yε = _ from hYε_eq, conj_unitary_mul]
      have hd : diagonal (fun i => (((eY i + ε) ^ (-1 : ℝ) : ℝ) : ℂ) * ((eY i + ε : ℝ) : ℂ)) =
          diagonal (fun _ => (1 : ℂ)) := by
        congr 1; ext i
        exact_mod_cast (by rw [Real.rpow_neg_one, inv_mul_cancel₀ (heY_pos i).ne'] :
          ((eY i + ε) ^ (-1 : ℝ)) * (eY i + ε) = 1)
      rw [hd, conj_unitary_one]
    have hY_mul_B1 : Yε * B1 = 1 := by
      rw [hB1_eq, show Yε = _ from hYε_eq, conj_unitary_mul]
      have hd : diagonal (fun i => ((eY i + ε : ℝ) : ℂ) * (((eY i + ε) ^ (-1 : ℝ) : ℝ) : ℂ)) =
          diagonal (fun _ => (1 : ℂ)) := by
        congr 1; ext i
        exact_mod_cast (by rw [Real.rpow_neg_one, mul_inv_cancel₀ (heY_pos i).ne'] :
          (eY i + ε) * ((eY i + ε) ^ (-1 : ℝ)) = 1)
      rw [hd, conj_unitary_one]
    have hbound2 : ((C ^ 2 : ℝ) • (B1 * B1) - Xε * Xε).PosSemidef := by
      have hconj := hbound1.mul_mul_conjTranspose_same B1
      rw [hB1_herm.eq] at hconj
      have heq1 : B1 * ((C ^ 2 : ℝ) • (1 : Matrix d d ℂ) - Yε * (Xε * Xε) * Yε) * B1 =
          (C ^ 2 : ℝ) • (B1 * B1) - Xε * Xε := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        congr 1
        calc B1 * (Yε * (Xε * Xε) * Yε) * B1
          _ = (B1 * Yε) * (Xε * Xε) * (Yε * B1) := by simp only [Matrix.mul_assoc]
          _ = Xε * Xε := by rw [hB1_mul_Y, hY_mul_B1, Matrix.one_mul, Matrix.mul_one]
      rwa [heq1] at hconj
    let A2 : Matrix d d ℂ := Xε * Xε
    let B2 : Matrix d d ℂ := (C ^ 2 : ℝ) • (B1 * B1)
    have hA2_psd : A2.PosSemidef := by
      simpa [A2, hXε_psd.1.eq] using Matrix.posSemidef_conjTranspose_mul_self Xε
    have hB2_psd : B2.PosSemidef := by
      have h1 : (B1 * B1).PosSemidef := by
        simpa [hB1_herm.eq] using Matrix.posSemidef_conjTranspose_mul_self B1
      exact h1.smul (sq_nonneg C)
    let s_nn : ℝ≥0 := ⟨s, hs0⟩
    have hs_mem : s_nn ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨Subtype.mk_le_mk.mpr hs0, hs1⟩
    have hlowner : CFC.nnrpow A2 s_nn ≤ CFC.nnrpow B2 s_nn :=
      CFC.monotone_nnrpow hs_mem (Matrix.le_iff.mpr hbound2)
    have hs_nn_pos : (0 : ℝ≥0) < s_nn := hs_pos
    rw [← mpow_eq_nnrpow hA2_psd hs_nn_pos, ← mpow_eq_nnrpow hB2_psd hs_nn_pos] at hlowner
    have hmpow_A2 : mpow A2 s = mpow Xε (2 * s) := by
      dsimp [A2]
      rw [show Xε = _ from hXε_eq, conj_unitary_mul]
      have hd1 : diagonal (fun i => ((eX i + ε : ℝ) : ℂ) * ((eX i + ε : ℝ) : ℂ)) =
          diagonal (fun i => (((eX i + ε) ^ (2 : ℝ) : ℝ) : ℂ)) := by
        congr 1; ext i; norm_cast; rw [← sq, ← Real.rpow_natCast (eX i + ε) 2]
      rw [hd1, mpow_eq_conj, mpow_eq_conj]
      congr 2; congr 1; ext i; congr 1
      rw [← Real.rpow_mul (heX_pos i).le]
    have hmpow_B2 : mpow B2 s = (C ^ (2 * s) : ℝ) • mpow Yε (-(2 * s)) := by
      dsimp [B2]
      rw [hB1_eq, conj_unitary_mul, conj_unitary_smul]
      have hd2 : diagonal (fun i => ((C ^ 2 : ℝ) : ℂ) *
            ((((eY i + ε) ^ (-1 : ℝ) : ℝ) : ℂ) * (((eY i + ε) ^ (-1 : ℝ) : ℝ) : ℂ))) =
          diagonal (fun i => ((C ^ 2 * ((eY i + ε) ^ (-1 : ℝ)) ^ 2 : ℝ) : ℂ)) := by
        congr 1; ext i; push_cast; ring
      rw [hd2, mpow_eq_conj, show Yε = _ from hYε_eq, mpow_eq_conj, conj_unitary_smul]
      congr 2; congr 1; ext i; rw [← Complex.ofReal_mul]; congr 1
      rw [Real.mul_rpow (sq_nonneg C) (sq_nonneg _), ← Real.rpow_natCast C 2,
        ← Real.rpow_mul hC_nn, ← Real.rpow_natCast ((eY i + ε) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul (Real.rpow_nonneg (heY_pos i).le _),
        ← Real.rpow_mul (heY_pos i).le]
      ring_nf
    change mpow A2 s ≤ mpow B2 s at hlowner
    have hlowner' := Matrix.le_iff.mp hlowner
    rw [hmpow_A2, hmpow_B2] at hlowner'
    let Ys := mpow Yε s
    have hYs_psd : Ys.PosSemidef := mpow_posSemidef hYε_psd s
    have hXs_psd : (mpow Xε s).PosSemidef := mpow_posSemidef hXε_psd s
    have hconj2 := hlowner'.mul_mul_conjTranspose_same Ys
    rw [hYs_psd.1.eq] at hconj2
    have hLHS : Ys * mpow Xε (2 * s) * Ys = (mpow Xε s * Ys)ᴴ * (mpow Xε s * Ys) := by
      rw [Matrix.conjTranspose_mul, hXs_psd.1.eq, hYs_psd.1.eq]
      have hX2s : mpow Xε s * mpow Xε s = mpow Xε (2 * s) := by
        dsimp [Xε]; rw [hXε_eq, mpow_eq_conj, conj_unitary_mul, mpow_eq_conj]
        congr 2; congr 1; ext i; norm_cast
        rw [← Real.rpow_add (heX_pos i), two_mul]
      calc Ys * mpow Xε (2 * s) * Ys
        _ = Ys * (mpow Xε s * mpow Xε s) * Ys := by rw [hX2s]
        _ = (Ys * mpow Xε s) * (mpow Xε s * Ys) := by simp only [Matrix.mul_assoc]
    have hRHS : Ys * ((C ^ (2 * s) : ℝ) • mpow Yε (-(2 * s))) * Ys = (C ^ (2 * s) : ℝ) • (1 : Matrix d d ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      dsimp [Ys, Yε]
      rw [hYε_eq, mpow_eq_conj, mpow_eq_conj, conj_unitary_mul, conj_unitary_mul]
      have hd : diagonal (fun i =>
          (((eY i + ε) ^ s : ℝ) : ℂ) * (((eY i + ε) ^ (-(2 * s)) : ℝ) : ℂ) * (((eY i + ε) ^ s : ℝ) : ℂ)) =
          diagonal (fun _ => (1 : ℂ)) := by
        congr 1; ext i; norm_cast
        rw [← Real.rpow_add (heY_pos i), ← Real.rpow_add (heY_pos i)]
        ring_nf; simp
      rw [hd, conj_unitary_one]
    have hbound3 : ((C ^ (2 * s) : ℝ) • (1 : Matrix d d ℂ) - (mpow Xε s * Ys)ᴴ * (mpow Xε s * Ys)).PosSemidef := by
      have heq3 : Ys * ((C ^ (2 * s) : ℝ) • mpow Yε (-(2 * s)) - mpow Xε (2 * s)) * Ys =
          (C ^ (2 * s) : ℝ) • (1 : Matrix d d ℂ) - (mpow Xε s * Ys)ᴴ * (mpow Xε s * Ys) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hLHS, hRHS]
      rwa [heq3] at hconj2
    have hnorm_sq : ‖mpow Xε s * Ys‖ ^ 2 ≤ (C ^ s) ^ 2 := by
      have hM : ((mpow Xε s * Ys)ᴴ * (mpow Xε s * Ys)).PosSemidef :=
        Matrix.posSemidef_conjTranspose_mul_self (mpow Xε s * Ys)
      have hnorm_le := norm_le_of_posSemidef_sub hM (Real.rpow_nonneg hC_nn (2 * s)) hbound3
      change ‖star (mpow Xε s * Ys) * (mpow Xε s * Ys)‖ ≤ _ at hnorm_le
      rw [CStarRing.norm_star_mul_self, ← sq] at hnorm_le
      have hCs : C ^ (2 * s) = (C ^ s) ^ 2 := by
        rw [← Real.rpow_natCast (C ^ s) 2, ← Real.rpow_mul hC_nn]; ring_nf
      rwa [hCs] at hnorm_le
    nlinarith [norm_nonneg (mpow Xε s * Ys), Real.rpow_nonneg hC_nn s]
  have htLHS : Tendsto (fun ε : ℝ => ‖mpow (X + ε • 1) s * mpow (Y + ε • 1) s‖)
      (𝓝[>] 0) (𝓝 ‖mpow X s * mpow Y s‖) :=
    ((mpow_add_smul_tendsto hX hs_pos).mul (mpow_add_smul_tendsto hY hs_pos)).norm
  have htRHS : Tendsto (fun ε : ℝ => ‖(X + ε • 1) * (Y + ε • 1)‖ ^ s)
      (𝓝[>] 0) (𝓝 (‖X * Y‖ ^ s)) := by
    have ht1 : Tendsto (fun ε : ℝ => X + ε • (1 : Matrix d d ℂ)) (𝓝[>] 0) (𝓝 X) := by
      have hadd : Tendsto (fun ε : ℝ => X + ε • (1 : Matrix d d ℂ)) (𝓝[>] 0) (𝓝 (X + (0 : ℝ) • 1)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
      simpa using hadd
    have ht2 : Tendsto (fun ε : ℝ => Y + ε • (1 : Matrix d d ℂ)) (𝓝[>] 0) (𝓝 Y) := by
      have hadd : Tendsto (fun ε : ℝ => Y + ε • (1 : Matrix d d ℂ)) (𝓝[>] 0) (𝓝 (Y + (0 : ℝ) • 1)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
      simpa using hadd
    have htn : Tendsto (fun ε : ℝ => ‖(X + ε • 1) * (Y + ε • 1)‖) (𝓝[>] 0) (𝓝 ‖X * Y‖) :=
      (ht1.mul ht2).norm
    exact ((Real.continuous_rpow_const hs_pos.le).continuousAt.tendsto).comp htn
  exact le_of_tendsto_of_tendsto htLHS htRHS (eventually_nhdsWithin_of_forall fun ε hε => hle_eps ε hε)

private abbrev Comb (n k : ℕ) : Type := {S : Finset (Fin n) // S.card = k}

private def wedge (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Comb n k) (Comb n k) ℂ :=
  Matrix.of fun I J => (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

private lemma wedge_mul (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    wedge n k (A * B) = wedge n k A * wedge n k B := by
  ext I J
  let f := I.1.orderEmbOfFin I.2
  let g := J.1.orderEmbOfFin J.2
  dsimp [wedge]
  change ((A * B).submatrix f g).det = ∑ K : Comb n k, (A.submatrix f (K.1.orderEmbOfFin K.2)).det *
    (B.submatrix (K.1.orderEmbOfFin K.2) g).det
  rw [Matrix.det_apply']
  have h1 : ∀ σ : Equiv.Perm (Fin k),
      (∏ p : Fin k, (A * B) (f (σ p)) (g p)) =
        ∑ c : (Fin k → Fin n), ∏ p : Fin k, A (f (σ p)) (c p) * B (c p) (g p) := by
    intro σ
    simp only [Matrix.mul_apply]
    exact Fintype.prod_sum (fun p j => A (f (σ p)) j * B j (g p))
  simp_rw [Matrix.submatrix_apply, h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ c : (Fin k → Fin n),
      (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ p : Fin k, A (f (σ p)) (c p) * B (c p) (g p)) =
        (∏ p : Fin k, B (c p) (g p)) * (A.submatrix f c).det := by
    intro c
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.submatrix_apply]
    ring
  simp_rw [h2]
  have hsplit : (∑ c : (Fin k → Fin n), (∏ p : Fin k, B (c p) (g p)) * (A.submatrix f c).det) =
      ∑ c : {c : Fin k → Fin n // Function.Injective c},
        (∏ p : Fin k, B (c.1 p) (g p)) * (A.submatrix f c.1).det := by
    classical
    rw [← Fintype.sum_subtype_add_sum_subtype (Function.Injective : (Fin k → Fin n) → Prop)]
    have hnoninj : (∑ c : {c : Fin k → Fin n // ¬ Function.Injective c},
        (∏ p : Fin k, B (c.1 p) (g p)) * (A.submatrix f c.1).det) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hc := c.2
      simp only [Function.Injective, not_forall, exists_prop] at hc
      rcases hc with ⟨p, q, hpq, hne⟩
      have hzero : (A.submatrix f c.1).det = 0 :=
        Matrix.det_zero_of_column_eq hne fun r => by simp [Matrix.submatrix_apply, hpq]
      rw [hzero, mul_zero]
    rw [hnoninj, add_zero]
  rw [hsplit]
  -- Bijection Comb n k × Equiv.Perm (Fin k) ≃ {c // Injective c}
  let toFun : Comb n k × Equiv.Perm (Fin k) → {c : Fin k → Fin n // Function.Injective c} :=
    fun ⟨K, τ⟩ => ⟨K.1.orderEmbOfFin K.2 ∘ τ, (K.1.orderEmbOfFin K.2).injective.comp τ.injective⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · rintro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ heq
      have hfn : (K₁.1.orderEmbOfFin K₁.2 ∘ τ₁) = (K₂.1.orderEmbOfFin K₂.2 ∘ τ₂) :=
        congrArg Subtype.val heq
      have hrange : Set.range (K₁.1.orderEmbOfFin K₁.2 ∘ τ₁) = Set.range (K₂.1.orderEmbOfFin K₂.2 ∘ τ₂) := by
        rw [hfn]
      rw [Set.range_comp, τ₁.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin,
        Set.range_comp, τ₂.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin] at hrange
      have hK : K₁ = K₂ := Subtype.ext (Finset.coe_inj.mp hrange)
      subst hK
      have hτ : τ₁ = τ₂ := Equiv.ext fun p => (K₁.1.orderEmbOfFin K₁.2).injective (congrFun hfn p)
      exact Prod.ext rfl hτ
    · rintro ⟨c, hc⟩
      let S := Finset.univ.image c
      have hS : S.card = k := by
        rw [Finset.card_image_of_injective _ hc, Finset.card_fin]
      let K : Comb n k := ⟨S, hS⟩
      let e := K.1.orderEmbOfFin K.2
      have hmem : ∀ p, c p ∈ Set.range e := by
        intro p
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem c (Finset.mem_univ p)
      let φ : Fin k → Fin k := fun p => Classical.choose (hmem p)
      have hφ_eq : ∀ p, e (φ p) = c p := fun p => Classical.choose_spec (hmem p)
      have hφ_inj : Function.Injective φ := fun p q hpq =>
        hc (by rw [← hφ_eq p, ← hφ_eq q, hpq])
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩)
      refine ⟨⟨K, τ⟩, Subtype.ext (funext fun p => hφ_eq p)⟩
  let eqv := Equiv.ofBijective toFun hbij
  rw [← eqv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  let e := K.1.orderEmbOfFin K.2
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (A.submatrix f (e ∘ τ)).det = ((Equiv.Perm.sign τ : ℤ) : ℂ) * (A.submatrix f e).det := by
    intro τ
    have heq : A.submatrix f (e ∘ τ) = (A.submatrix f e).submatrix id τ := by
      ext p q; rfl
    rw [heq, Matrix.det_permute']
  have hsum : (∑ τ : Equiv.Perm (Fin k), (∏ p : Fin k, B (e (τ p)) (g p)) * (A.submatrix f (e ∘ τ)).det) =
      (A.submatrix f e).det * (B.submatrix e g).det := by
    simp_rw [hperm]
    conv_rhs => rhs; rw [Matrix.det_apply']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.submatrix_apply]
    ring
  simpa [eqv, toFun, e] using hsum

private lemma wedge_one (n k : ℕ) : wedge n k 1 = 1 := by
  ext I J
  dsimp [wedge]
  by_cases h : I = J
  · subst h
    rw [Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
      ext p q
      simp [Matrix.submatrix_apply, Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · rw [Matrix.one_apply_ne h]
    have hne : I.1 ≠ J.1 := fun heq => h (Subtype.ext heq)
    have hnsub : ¬ I.1 ⊆ J.1 := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    rw [Finset.not_subset] at hnsub
    rcases hnsub with ⟨i, hiI, hiJ⟩
    have hmem : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hiI
    rcases hmem with ⟨p, hp⟩
    refine Matrix.det_eq_zero_of_row_eq_zero p fun q => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro heq
    apply hiJ
    have hmemJ : J.1.orderEmbOfFin J.2 q ∈ (J.1 : Set (Fin n)) := by
      rw [← Finset.range_orderEmbOfFin J.1 J.2]
      exact Set.mem_range_self q
    rwa [← heq, hp] at hmemJ

private lemma wedge_conjTranspose (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    wedge n k Aᴴ = (wedge n k A)ᴴ := by
  ext I J
  dsimp [wedge]
  have hsub : Aᴴ.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      (A.submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2))ᴴ := by
    ext p q; rfl
  rw [hsub, Matrix.det_conjTranspose]
  rfl

private lemma wedge_diagonal (n k : ℕ) (d : Fin n → ℂ) :
    wedge n k (diagonal d) = diagonal (fun I : Comb n k => ∏ i ∈ I.1, d i) := by
  ext I J
  dsimp [wedge]
  by_cases h : I = J
  · subst h
    rw [Matrix.diagonal_apply_eq]
    have hsub : (diagonal d).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
        diagonal (d ∘ I.1.orderEmbOfFin I.2) := by
      ext p q; simp [Matrix.submatrix_apply, diagonal, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
    have hrange : Finset.univ.image (I.1.orderEmbOfFin I.2) = I.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.mem_range.trans (Set.ext_iff.mp (Finset.range_orderEmbOfFin I.1 I.2) x)
    conv_rhs => rw [← hrange]
    rw [Finset.prod_image (fun a _ b _ hab => (I.1.orderEmbOfFin I.2).injective hab)]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    have hne : I.1 ≠ J.1 := fun heq => h (Subtype.ext heq)
    have hnsub : ¬ I.1 ⊆ J.1 := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    rw [Finset.not_subset] at hnsub
    rcases hnsub with ⟨i, hiI, hiJ⟩
    have hmem : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hiI
    rcases hmem with ⟨p, hp⟩
    refine Matrix.det_eq_zero_of_row_eq_zero p fun q => ?_
    rw [Matrix.submatrix_apply]
    refine Matrix.diagonal_apply_ne d ?_
    intro heq
    apply hiJ
    have hmemJ : J.1.orderEmbOfFin J.2 q ∈ (J.1 : Set (Fin n)) := by
      rw [← Finset.range_orderEmbOfFin J.1 J.2]
      exact Set.mem_range_self q
    rwa [← heq, hp] at hmemJ

private lemma wedge_unitary (n k : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    wedge n k (U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Comb n k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change wedge n k U * (wedge n k U)ᴴ = 1
  rw [← wedge_conjTranspose, ← wedge_mul, unitary_mul_conjTranspose, wedge_one]

private lemma wedge_mpow (n k : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (r : ℝ) :
    wedge n k (mpow A r) = mpow (wedge n k A) r := by
  let U := hA.1.eigenvectorUnitary
  let e := hA.1.eigenvalues
  let W : Matrix.unitaryGroup (Comb n k) ℂ := ⟨wedge n k U, wedge_unitary n k U⟩
  have hspec := posSemidef_spectral hA
  have hwedgeA : wedge n k A =
      (W : Matrix (Comb n k) (Comb n k) ℂ) * diagonal (fun I : Comb n k => ((∏ i ∈ I.1, e i : ℝ) : ℂ)) *
        (W : Matrix (Comb n k) (Comb n k) ℂ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [wedge_mul, wedge_mul, wedge_conjTranspose, wedge_diagonal]
    congr 2; congr 1; ext I; push_cast; rfl
  have hwedge_mpow : wedge n k (mpow A r) =
      (W : Matrix (Comb n k) (Comb n k) ℂ) * diagonal (fun I : Comb n k => ((∏ i ∈ I.1, (e i) ^ r : ℝ) : ℂ)) *
        (W : Matrix (Comb n k) (Comb n k) ℂ)ᴴ := by
    conv_lhs => rw [hspec, mpow_eq_conj]
    rw [wedge_mul, wedge_mul, wedge_conjTranspose, wedge_diagonal]
    congr 2; congr 1; ext I; push_cast; rfl
  rw [hwedgeA, hwedge_mpow, mpow_eq_conj]
  congr 2; congr 1; ext I; congr 1
  exact Real.finsetProd_rpow I.1 e (fun i _ => hA.eigenvalues_nonneg i) r

private lemma norm_conj_unitary_eq {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    ‖(U : Matrix d d ℂ) * M * (U : Matrix d d ℂ)ᴴ‖ = ‖M‖ := by
  have hU_le : ‖(U : Matrix d d ℂ)‖ ≤ 1 := by
    have hsq : ‖(U : Matrix d d ℂ)‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      change ‖(U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)‖ ≤ 1
      rw [unitary_conjTranspose_mul]
      exact l2_norm_one_le
    nlinarith [norm_nonneg (U : Matrix d d ℂ)]
  have hUh_le : ‖(U : Matrix d d ℂ)ᴴ‖ ≤ 1 := by
    change ‖star (U : Matrix d d ℂ)‖ ≤ 1
    rwa [norm_star]
  have hbound : ∀ (A B C : Matrix d d ℂ), ‖A‖ ≤ 1 → ‖C‖ ≤ 1 → ‖A * B * C‖ ≤ ‖B‖ := by
    intro A B C hA hC
    have h1 : ‖A * B * C‖ ≤ ‖A * B‖ * ‖C‖ := norm_mul_le _ _
    have h2 : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := norm_mul_le _ _
    nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg C, norm_nonneg (A * B)]
  apply le_antisymm
  · exact hbound _ M _ hU_le hUh_le
  · have hM_eq : (U : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * M * (U : Matrix d d ℂ)ᴴ) * (U : Matrix d d ℂ) = M := by
      calc (U : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * M * (U : Matrix d d ℂ)ᴴ) * (U : Matrix d d ℂ)
        _ = ((U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) * M * ((U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hM_eq]
    exact hbound _ _ _ hUh_le hU_le

private lemma norm_diagonal_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (D : d → ℝ) (hD : ∀ i, 0 ≤ D i) (hne : (Finset.univ : Finset d).Nonempty) :
    ‖diagonal (fun i => (D i : ℂ))‖ = Finset.univ.sup' hne D := by
  let S := Finset.univ.sup' hne D
  have hS_nn : 0 ≤ S := le_trans (hD hne.choose) (Finset.le_sup' D (Finset.mem_univ hne.choose))
  let Mdiag : Matrix d d ℂ := diagonal (fun i => (D i : ℂ))
  let f : EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Mdiag
  have hf_norm : ‖Mdiag‖ = ‖f‖ := Matrix.l2_opNorm_def Mdiag
  have hf_apply : ∀ (v : EuclideanSpace ℂ d) (i : d), (f v).ofLp i = (D i : ℂ) * v.ofLp i := by
    intro v i
    change (Matrix.toLpLin 2 2 Mdiag v).ofLp i = _
    rw [Matrix.toLpLin_apply]
    change (diagonal (fun j => (D j : ℂ)) *ᵥ v.ofLp) i = _
    rw [Matrix.mulVec_diagonal]
  rw [hf_norm]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound f hS_nn fun v => ?_
    have hsq : ‖f v‖ ^ 2 ≤ (S * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hf_apply v i, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD i), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hD i) (Finset.le_sup' D (Finset.mem_univ i)) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (f v), mul_nonneg hS_nn (norm_nonneg v)]
  · rw [Finset.sup'_le_iff]
    intro i _
    let x : d → ℂ := fun j => if j = i then 1 else 0
    let v : EuclideanSpace ℂ d := WithLp.toLp 2 x
    have hv : ‖v‖ = 1 := by
      have hv2 : ‖v‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have heq : (∑ j : d, ‖v.ofLp j‖ ^ 2) = ∑ j : d, if j = i then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change ‖x j‖ ^ 2 = _
          dsimp [x]; split_ifs <;> simp
        rw [heq, Finset.sum_ite_eq' Finset.univ i (fun _ => (1 : ℝ)), if_pos (Finset.mem_univ i)]
      nlinarith [norm_nonneg v]
    have hle := ContinuousLinearMap.le_opNorm f v
    rw [hv, mul_one] at hle
    have hsq2 : ‖f v‖ ^ 2 = (D i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have heq : (∑ j : d, ‖(f v).ofLp j‖ ^ 2) = ∑ j : d, if j = i then (D i) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hf_apply v j]
        change ‖(D j : ℂ) * x j‖ ^ 2 = _
        dsimp [x]; split_ifs with h
        · subst h; simp [Complex.norm_real, Real.norm_of_nonneg (hD j)]
        · simp
      rw [heq, Finset.sum_ite_eq' Finset.univ i (fun _ => (D i) ^ 2), if_pos (Finset.mem_univ i)]
    have hto : ‖f v‖ = D i := by nlinarith [norm_nonneg (f v), hD i]
    rwa [hto] at hle

private def descEig (n : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) : Fin n → ℝ :=
  let e := hA.1.eigenvalues
  let σ := Tuple.sort (fun i => OrderDual.toDual (e i))
  fun j => e (σ j)

private lemma descEig_antitone (n : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    Antitone (descEig n hA) := by
  intro i j hij
  exact Tuple.monotone_sort (fun i => OrderDual.toDual (hA.1.eigenvalues i)) hij

private lemma descEig_nonneg (n : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (j : Fin n) :
    0 ≤ descEig n hA j :=
  hA.eigenvalues_nonneg _

private lemma descEig_sum (n : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (∑ j : Fin n, descEig n hA j) = A.trace.re := by
  let σ := Tuple.sort (fun i => OrderDual.toDual (hA.1.eigenvalues i))
  have h1 : (∑ j : Fin n, descEig n hA j) = ∑ i : Fin n, hA.1.eigenvalues i :=
    Equiv.sum_comp σ (fun i => hA.1.eigenvalues i)
  rw [h1]
  have htr : A.trace = ∑ i : Fin n, (hA.1.eigenvalues i : ℂ) := by
    conv_lhs => rw [posSemidef_spectral hA, Matrix.trace_mul_cycle]
    rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.re_sum]
  simp

private lemma norm_wedge_eq_prod_descEig (n k : ℕ) (hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ‖wedge n k A‖ = ∏ j : Fin k, descEig n hA ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  let U := hA.1.eigenvectorUnitary
  let e := hA.1.eigenvalues
  let σ := Tuple.sort (fun i => OrderDual.toDual (e i))
  let W : Matrix.unitaryGroup (Comb n k) ℂ := ⟨wedge n k U, wedge_unitary n k U⟩
  have hwedge : wedge n k A =
      (W : Matrix (Comb n k) (Comb n k) ℂ) * diagonal (fun I : Comb n k => ((∏ i ∈ I.1, e i : ℝ) : ℂ)) *
        (W : Matrix (Comb n k) (Comb n k) ℂ)ᴴ := by
    conv_lhs => rw [posSemidef_spectral hA]
    rw [wedge_mul, wedge_mul, wedge_conjTranspose, wedge_diagonal]
    congr 2; congr 1; ext I; push_cast; rfl
  rw [hwedge, norm_conj_unitary_eq]
  have hne : (Finset.univ : Finset (Comb n k)).Nonempty := by
    let S0 : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
    have hS0 : S0.card = k := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
    exact ⟨⟨S0, hS0⟩, Finset.mem_univ _⟩
  rw [norm_diagonal_nonneg (fun I : Comb n k => ∏ i ∈ I.1, e i)
    (fun I => Finset.prod_nonneg fun i _ => hA.eigenvalues_nonneg i) hne]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro I _
    let T : Finset (Fin n) := I.1.image σ.symm
    have hT : T.card = k := by
      rw [Finset.card_image_of_injective _ σ.symm.injective, I.2]
    have hprod_eq : (∏ i ∈ I.1, e i) = ∏ t ∈ T, descEig n hA t := by
      dsimp [T, descEig]
      rw [Finset.prod_image (fun a _ b _ hab => σ.symm.injective hab)]
      refine Finset.prod_congr rfl fun i _ => ?_
      change e i = e (σ (σ.symm i))
      rw [Equiv.apply_symm_apply]
    rw [hprod_eq]
    let f := T.orderEmbOfFin hT
    have hprod_T : (∏ t ∈ T, descEig n hA t) = ∏ j : Fin k, descEig n hA (f j) := by
      have hinj := f.injective
      rw [← Finset.prod_image (f := descEig n hA) (fun a _ b _ hab => hinj hab)]
      congr 1; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact (Set.ext_iff.mp (Finset.range_orderEmbOfFin T hT) x).symm
    rw [hprod_T]
    have hle_idx : ∀ j : Fin k, (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin n) ≤ f j := by
      intro j
      change j.1 ≤ (f j).1
      have hind : ∀ (m : ℕ) (hm : m < k), m ≤ (f ⟨m, hm⟩).1 := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hm0 : m < k := Nat.lt_of_succ_lt hm
          have hlt : (f ⟨m, hm0⟩).1 < (f ⟨m + 1, hm⟩).1 := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
          have ih' := ih hm0
          omega
      exact hind j.1 j.2
    exact Finset.prod_le_prod (fun j _ => descEig_nonneg n hA (f j))
      (fun j _ => descEig_antitone n hA (hle_idx j))
  · let T0 : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
    let S0 : Finset (Fin n) := T0.image σ
    have hS0 : S0.card = k := by
      rw [Finset.card_image_of_injective _ σ.injective,
        Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
    let I0 : Comb n k := ⟨S0, hS0⟩
    have heq : (∏ j : Fin k, descEig n hA ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = ∏ i ∈ I0.1, e i := by
      dsimp [I0, S0, T0, descEig]
      rw [Finset.prod_image (fun a _ b _ hab => σ.injective hab)]
      rw [Finset.prod_image (fun a _ b _ hab => Fin.castLE_injective hk hab)]
      rfl
    rw [heq]
    exact Finset.le_sup' (fun I : Comb n k => ∏ i ∈ I.1, e i) (Finset.mem_univ I0)

private lemma sum_le_sum_of_prod_le_fin {k : ℕ} (x y : Fin k → ℝ)
    (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ i, 0 ≤ y i)
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hprod : ∀ m (hm : m ≤ k),
        (∏ i : Fin m, x ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ≤
          ∏ i : Fin m, y ⟨i.1, lt_of_lt_of_le i.2 hm⟩) :
    (∑ i : Fin k, x i) ≤ ∑ i : Fin k, y i := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hall : ∀ i : Fin (k + 1), 0 < x i
    · have hy_pos : ∀ i : Fin (k + 1), 0 < y i := by
        intro i
        by_contra hle
        push Not at hle
        have hy0 : y i = 0 := le_antisymm hle (hy_nn i)
        have hpr := hprod (i.1 + 1) i.2
        have hpos_lhs : 0 < ∏ j : Fin (i.1 + 1), x ⟨j.1, lt_of_lt_of_le j.2 i.2⟩ :=
          Finset.prod_pos fun j _ => hall _
        have hzero_rhs : (∏ j : Fin (i.1 + 1), y ⟨j.1, lt_of_lt_of_le j.2 i.2⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨i.1, Nat.lt_succ_self _⟩) (by simpa using hy0)
        linarith
      let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m,
        if hj : j < k + 1 then Real.log (x ⟨j, hj⟩) - Real.log (y ⟨j, hj⟩) else 0
      let g : ℕ → ℝ := fun j => if hj : j < k + 1 then x ⟨j, hj⟩ else 0
      have hS_le : ∀ m ≤ k + 1, S m ≤ 0 := by
        intro m hm
        have hpr := hprod m hm
        have hlog_lhs : (∑ j : Fin m, Real.log (x ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) =
            Real.log (∏ j : Fin m, x ⟨j.1, lt_of_lt_of_le j.2 hm⟩) :=
          (Real.log_prod fun j _ => (hall _).ne').symm
        have hlog_rhs : (∑ j : Fin m, Real.log (y ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) =
            Real.log (∏ j : Fin m, y ⟨j.1, lt_of_lt_of_le j.2 hm⟩) :=
          (Real.log_prod fun j _ => (hy_pos _).ne').symm
        have hpos1 : 0 < ∏ j : Fin m, x ⟨j.1, lt_of_lt_of_le j.2 hm⟩ :=
          Finset.prod_pos fun j _ => hall _
        have hlog_le : Real.log (∏ j : Fin m, x ⟨j.1, lt_of_lt_of_le j.2 hm⟩) ≤
            Real.log (∏ j : Fin m, y ⟨j.1, lt_of_lt_of_le j.2 hm⟩) :=
          Real.log_le_log hpos1 hpr
        have hsum_eq : S m = (∑ j : Fin m, Real.log (x ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) -
            ∑ j : Fin m, Real.log (y ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := by
          rw [← Finset.sum_sub_distrib]
          have hcongr : (∑ j : Fin m, (Real.log (x ⟨j.1, lt_of_lt_of_le j.2 hm⟩) -
              Real.log (y ⟨j.1, lt_of_lt_of_le j.2 hm⟩))) =
              ∑ j : Fin m, if hj : j.1 < k + 1 then Real.log (x ⟨j.1, hj⟩) - Real.log (y ⟨j.1, hj⟩) else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [dif_pos (lt_of_lt_of_le j.2 hm)]
          rw [hcongr, Fin.sum_univ_eq_sum_range (fun j =>
            if hj : j < k + 1 then Real.log (x ⟨j, hj⟩) - Real.log (y ⟨j, hj⟩) else 0) m]
        linarith
      have hterm : ∀ i : Fin (k + 1), x i - y i ≤ x i * (Real.log (x i) - Real.log (y i)) := by
        intro i
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hy_pos i) (hall i))
        rw [Real.log_div (hy_pos i).ne' (hall i).ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (hx_nn i)
        have hsimp : x i * (y i / x i - 1) = y i - x i := by
          field_simp [(hall i).ne']
        linarith
      have hsum1 : (∑ i : Fin (k + 1), x i) - ∑ i : Fin (k + 1), y i ≤
          ∑ i : Fin (k + 1), x i * (Real.log (x i) - Real.log (y i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => hterm i
      have habel : ∀ m : ℕ,
          (∑ j ∈ Finset.range (m + 1), g j * (S (j + 1) - S j)) =
            g m * S (m + 1) + ∑ j ∈ Finset.range m, (g j - g (j + 1)) * S (j + 1) := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
          have hS0 : S 0 = 0 := by simp [S]
          rw [hS0, sub_zero]
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, Finset.sum_range_succ]
          ring
      have hsum_abel_nonpos : (∑ i : Fin (k + 1), x i * (Real.log (x i) - Real.log (y i))) ≤ 0 := by
        have heq_s : (∑ i : Fin (k + 1), x i * (Real.log (x i) - Real.log (y i))) =
            ∑ j ∈ Finset.range (k + 1), g j * (S (j + 1) - S j) := by
          have hcongr : (∑ i : Fin (k + 1), x i * (Real.log (x i) - Real.log (y i))) =
              ∑ i : Fin (k + 1), if hj : i.1 < k + 1 then
                x ⟨i.1, hj⟩ * (Real.log (x ⟨i.1, hj⟩) - Real.log (y ⟨i.1, hj⟩)) else 0 :=
            Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
          rw [hcongr, Fin.sum_univ_eq_sum_range (fun j =>
            if hj : j < k + 1 then x ⟨j, hj⟩ * (Real.log (x ⟨j, hj⟩) - Real.log (y ⟨j, hj⟩)) else 0) (k + 1)]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [dif_pos hj]
          dsimp [g]
          rw [dif_pos hj]
          congr 1
          dsimp [S]
          rw [Finset.sum_range_succ, dif_pos hj]
          ring
        rw [heq_s, habel k]
        refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos ?_ (hS_le (k + 1) le_rfl)) ?_
        · dsimp [g]; split_ifs with hk
          · exact hx_nn _
          · exact le_rfl
        · refine Finset.sum_nonpos fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hj1 : j + 1 < k + 1 := Nat.succ_lt_succ hj
          have hj0 : j < k + 1 := Nat.lt_trans (Nat.lt_succ_self j) hj1
          refine mul_nonpos_of_nonneg_of_nonpos ?_ (hS_le (j + 1) (Nat.le_of_lt hj1))
          dsimp [g]
          rw [dif_pos hj0, dif_pos hj1]
          have hle : (⟨j, hj0⟩ : Fin (k + 1)) ≤ ⟨j + 1, hj1⟩ := Fin.mk_le_mk.mpr (Nat.le_succ j)
          linarith [hx_anti hle]
      linarith
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hx_last : x (Fin.last k) = 0 := by
        have hle := hx_anti (Fin.le_last i0)
        exact le_antisymm (le_trans hle hi0) (hx_nn _)
      have ih' := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
        (fun i => hx_nn _) (fun i => hy_nn _)
        (fun i j hij => hx_anti (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i j hij => hy_anti (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun m hm => hprod m (Nat.le_succ_of_le hm))
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hx_last]
      linarith [hy_nn (Fin.last k)]

private lemma araki_lieb_thirring_fin {n : ℕ}
    {σ Z : Matrix (Fin n) (Fin n) ℂ} (hσ : σ.PosSemidef) (hZ : Z.PosSemidef)
    {p : ℝ} (hp : 1 < p) :
    (mpow (mpow σ (1 / (2 * p)) * Z * mpow σ (1 / (2 * p))) p).trace.re ≤
      (σ * mpow Z p).trace.re := by
  have hp_pos : 0 < p := by linarith
  have hs0 : 0 ≤ 1 / p := by positivity
  have hs1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp.le (by positivity)
  let s1 := 1 / (2 * p)
  let A : Matrix (Fin n) (Fin n) ℂ := mpow σ s1 * Z * mpow σ s1
  let M : Matrix (Fin n) (Fin n) ℂ := mpow σ s1 * mpow Z (1 / 2)
  have hZ12_psd : (mpow Z (1 / 2)).PosSemidef := mpow_posSemidef hZ (1 / 2)
  have hσs1_psd : (mpow σ s1).PosSemidef := mpow_posSemidef hσ s1
  have hZ_half_sq : mpow Z (1 / 2) * mpow Z (1 / 2) = Z := by
    conv_lhs => rw [posSemidef_spectral hZ, mpow_eq_conj, conj_unitary_mul]
    conv_rhs => rw [posSemidef_spectral hZ]
    congr 2; congr 1; ext i
    by_cases h0 : hZ.1.eigenvalues i = 0
    · simp [h0]
    · have hpos : 0 < hZ.1.eigenvalues i := lt_of_le_of_ne (hZ.eigenvalues_nonneg i) (Ne.symm h0)
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; norm_num
  have hA_eq : A = M * Mᴴ := by
    dsimp [A, M]
    rw [Matrix.conjTranspose_mul, hσs1_psd.1.eq, hZ12_psd.1.eq]
    calc mpow σ s1 * Z * mpow σ s1
      _ = mpow σ s1 * (mpow Z (1 / 2) * mpow Z (1 / 2)) * mpow σ s1 := by rw [hZ_half_sq]
      _ = (mpow σ s1 * mpow Z (1 / 2)) * (mpow Z (1 / 2) * mpow σ s1) := by simp only [Matrix.mul_assoc]
  have hA_psd : A.PosSemidef := by
    rw [hA_eq]
    have hMM : M * Mᴴ = Mᴴᴴ * Mᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [hMM]; exact Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  let LHS_mat := mpow A p
  let RHS_mat := mpow σ (1 / 2) * mpow Z p * mpow σ (1 / 2)
  have hLHS_psd : LHS_mat.PosSemidef := mpow_posSemidef hA_psd p
  have hZp_psd : (mpow Z p).PosSemidef := mpow_posSemidef hZ p
  have hσ12_psd : (mpow σ (1 / 2)).PosSemidef := mpow_posSemidef hσ (1 / 2)
  have hRHS_psd : RHS_mat.PosSemidef := by
    dsimp [RHS_mat]
    have heq : mpow σ (1 / 2) * mpow Z p * mpow σ (1 / 2) =
        mpow σ (1 / 2) * mpow Z p * (mpow σ (1 / 2))ᴴ := by rw [hσ12_psd.1.eq]
    rw [heq]; exact hZp_psd.mul_mul_conjTranspose_same (mpow σ (1 / 2))
  have hprod_k : ∀ k (hk : k ≤ n),
      (∏ j : Fin k, descEig n hLHS_psd ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ≤
        ∏ j : Fin k, descEig n hRHS_psd ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
    intro k hk
    rw [← norm_wedge_eq_prod_descEig n k hk hLHS_psd, ← norm_wedge_eq_prod_descEig n k hk hRHS_psd]
    have hLHS_wedge : wedge n k LHS_mat = mpow (wedge n k A) p := by
      dsimp [LHS_mat]; exact wedge_mpow n k hA_psd p
    have hwedgeA_psd : (wedge n k A).PosSemidef := by
      rw [hA_eq, wedge_mul, wedge_conjTranspose]
      have hMM : wedge n k M * (wedge n k M)ᴴ = (wedge n k M)ᴴᴴ * (wedge n k M)ᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hMM]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnorm_mpow : ∀ {α : Type} [Fintype α] [DecidableEq α] {H : Matrix α α ℂ}
        (hH : H.PosSemidef) {r : ℝ} (hr : 0 < r) [Nonempty α],
        ‖mpow H r‖ = ‖H‖ ^ r := by
      intro α _ _ H hH r hr _
      have hneF : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
      rw [posSemidef_spectral hH, mpow_eq_conj, norm_conj_unitary_eq, norm_conj_unitary_eq,
        norm_diagonal_nonneg _ (fun i => hH.eigenvalues_nonneg i) hneF,
        norm_diagonal_nonneg (fun i => _ ^ r) (fun i => Real.rpow_nonneg (hH.eigenvalues_nonneg i) r) hneF]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro i _
        exact Real.rpow_le_rpow (hH.eigenvalues_nonneg i) (Finset.le_sup' _ (Finset.mem_univ i)) hr.le
      · rcases Finset.exists_mem_eq_sup' hneF hH.1.eigenvalues with ⟨i0, _, hi0⟩
        rw [hi0]
        exact Finset.le_sup' (fun i => hH.1.eigenvalues i ^ r) (Finset.mem_univ i0)
    have hneComb : Nonempty (Comb n k) := by
      let S0 : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
      exact ⟨⟨S0, by rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]⟩⟩
    rw [hLHS_wedge, hnorm_mpow hwedgeA_psd hp_pos]
    have hnorm_wA : ‖wedge n k A‖ = ‖wedge n k M‖ ^ 2 := by
      rw [hA_eq, wedge_mul, wedge_conjTranspose]
      have hMM : wedge n k M * (wedge n k M)ᴴ = (wedge n k M)ᴴᴴ * (wedge n k M)ᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hMM]
      change ‖star (wedge n k M)ᴴ * (wedge n k M)ᴴ‖ = _
      rw [CStarRing.norm_star_mul_self]
      change ‖star (wedge n k M)‖ * ‖star (wedge n k M)‖ = _
      rw [norm_star, sq]
    rw [hnorm_wA]
    let Xk := mpow (wedge n k σ) (1 / 2)
    let Yk := mpow (wedge n k Z) (p / 2)
    have hwedge_psd : ∀ {Q : Matrix (Fin n) (Fin n) ℂ}, Q.PosSemidef → (wedge n k Q).PosSemidef := by
      intro Q hQ
      rw [posSemidef_spectral hQ, wedge_mul, wedge_mul, wedge_conjTranspose, wedge_diagonal]
      exact Matrix.PosSemidef.mul_mul_conjTranspose_same (by
        rw [Matrix.posSemidef_diagonal_iff]; intro I
        rw [← Complex.ofReal_prod]
        exact Complex.zero_le_real.mpr (Finset.prod_nonneg fun i _ => hQ.eigenvalues_nonneg i)) _
    have hXk_psd : Xk.PosSemidef := mpow_posSemidef (hwedge_psd hσ) (1 / 2)
    have hYk_psd : Yk.PosSemidef := mpow_posSemidef (hwedge_psd hZ) (p / 2)
    have hmpow_mpow : ∀ {A0 : Matrix (Fin n) (Fin n) ℂ} (hA0 : A0.PosSemidef) (r₁ r₂ : ℝ),
        mpow (mpow A0 r₁) r₂ = mpow A0 (r₁ * r₂) := by
      intro A0 hA0 r₁ r₂
      conv_lhs => rw [posSemidef_spectral hA0, mpow_eq_conj, mpow_eq_conj]
      conv_rhs => rw [posSemidef_spectral hA0, mpow_eq_conj]
      congr 2; congr 1; ext i; congr 1
      exact (Real.rpow_mul (hA0.eigenvalues_nonneg i) r₁ r₂).symm
    have hM_eq : wedge n k M = mpow Xk (1 / p) * mpow Yk (1 / p) := by
      dsimp [M, Xk, Yk]
      rw [wedge_mul, ← wedge_mpow n k hσ (1 / 2), ← wedge_mpow n k hZ (p / 2),
        ← wedge_mpow n k (mpow_posSemidef hσ (1 / 2)) (1 / p),
        ← wedge_mpow n k (mpow_posSemidef hZ (p / 2)) (1 / p),
        hmpow_mpow hσ (1 / 2) (1 / p), hmpow_mpow hZ (p / 2) (1 / p)]
      congr 2
      · dsimp [s1]; ring
      · field_simp [hp_pos.ne']
    have hcordes := cordes_ineq hXk_psd hYk_psd hs0 hs1
    rw [← hM_eq] at hcordes
    have hpow : (‖wedge n k M‖ ^ 2) ^ p ≤ ((‖Xk * Yk‖ ^ (1 / p)) ^ 2) ^ p := by
      refine Real.rpow_le_rpow (sq_nonneg _) ?_ hp_pos.le
      exact pow_le_pow_left₀ (norm_nonneg _) hcordes 2
    have hRHS_norm : ((‖Xk * Yk‖ ^ (1 / p)) ^ 2) ^ p = ‖wedge n k RHS_mat‖ := by
      have h1 : ((‖Xk * Yk‖ ^ (1 / p)) ^ 2) ^ p = ‖Xk * Yk‖ ^ 2 := by
        rw [← Real.rpow_natCast (‖Xk * Yk‖ ^ (1 / p)) 2, ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_mul (norm_nonneg _)]
        have hexp : 1 / p * ((2 : ℕ) : ℝ) * p = ((2 : ℕ) : ℝ) := by
          push_cast; field_simp [hp_pos.ne']
        rw [hexp, Real.rpow_natCast]
      rw [h1]
      have h2 : ‖Xk * Yk‖ ^ 2 = ‖(Xk * Yk) * (Xk * Yk)ᴴ‖ := by
        have hMM : (Xk * Yk) * (Xk * Yk)ᴴ = (Xk * Yk)ᴴᴴ * (Xk * Yk)ᴴ := by
          rw [Matrix.conjTranspose_conjTranspose]
        rw [hMM]
        change _ = ‖star (Xk * Yk)ᴴ * (Xk * Yk)ᴴ‖
        rw [CStarRing.norm_star_mul_self]
        change _ = ‖star (Xk * Yk)‖ * ‖star (Xk * Yk)‖
        rw [norm_star, sq]
      rw [h2]
      congr 1
      rw [Matrix.conjTranspose_mul, hXk_psd.1.eq, hYk_psd.1.eq]
      have hYk_sq : Yk * Yk = wedge n k (mpow Z p) := by
        dsimp [Yk]
        rw [← wedge_mpow n k hZ (p / 2), ← wedge_mul]
        congr 1
        conv_lhs => rw [posSemidef_spectral hZ, mpow_eq_conj, conj_unitary_mul]
        conv_rhs => rw [posSemidef_spectral hZ, mpow_eq_conj]
        congr 2; congr 1; ext i
        by_cases h0 : hZ.1.eigenvalues i = 0
        · simp [h0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (by linarith : p / 2 ≠ 0)]
        · have hpos : 0 < hZ.1.eigenvalues i := lt_of_le_of_ne (hZ.eigenvalues_nonneg i) (Ne.symm h0)
          rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; ring_nf
      calc (Xk * Yk) * (Yk * Xk)
        _ = Xk * (Yk * Yk) * Xk := by simp only [Matrix.mul_assoc]
        _ = wedge n k (mpow σ (1 / 2)) * wedge n k (mpow Z p) * wedge n k (mpow σ (1 / 2)) := by
            rw [hYk_sq]; dsimp [Xk]; rw [← wedge_mpow n k hσ (1 / 2)]
        _ = wedge n k RHS_mat := by dsimp [RHS_mat]; rw [wedge_mul, wedge_mul]
    exact le_trans hpow hRHS_norm.le
  have hsum_eig := sum_le_sum_of_prod_le_fin (descEig n hLHS_psd) (descEig n hRHS_psd)
    (descEig_nonneg n hLHS_psd) (descEig_nonneg n hRHS_psd)
    (descEig_antitone n hLHS_psd) (descEig_antitone n hRHS_psd) hprod_k
  rw [descEig_sum n hLHS_psd, descEig_sum n hRHS_psd] at hsum_eig
  have htr_eq : RHS_mat.trace.re = (σ * mpow Z p).trace.re := by
    dsimp [RHS_mat]
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hσ_sq : mpow σ (1 / 2) * mpow σ (1 / 2) = σ := by
      conv_lhs => rw [posSemidef_spectral hσ, mpow_eq_conj, conj_unitary_mul]
      conv_rhs => rw [posSemidef_spectral hσ]
      congr 2; congr 1; ext i
      by_cases h0 : hσ.1.eigenvalues i = 0
      · simp [h0]
      · have hpos : 0 < hσ.1.eigenvalues i := lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm h0)
        rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; norm_num
    rw [← Matrix.mul_assoc, hσ_sq]
  linarith

private lemma reindex_mul' {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (A B : Matrix d₁ d₁ ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun k => A (e.symm i) k * B k (e.symm j))).symm

private lemma reindex_mem_unitary {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (U : Matrix.unitaryGroup d₁ ℂ) :
    Matrix.reindex e e (U : Matrix d₁ d₁ ℂ) ∈ Matrix.unitaryGroup d₂ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.reindex e e (U : Matrix d₁ d₁ ℂ) * (Matrix.reindex e e (U : Matrix d₁ d₁ ℂ))ᴴ = 1
  have h1 : (Matrix.reindex e e (U : Matrix d₁ d₁ ℂ))ᴴ = Matrix.reindex e e (U : Matrix d₁ d₁ ℂ)ᴴ := by
    ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h1, ← reindex_mul', unitary_mul_conjTranspose]
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma reindex_posSemidef {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) {A : Matrix d₁ d₁ ℂ} (hA : A.PosSemidef) :
    (Matrix.reindex e e A).PosSemidef := by
  change (A.submatrix e.symm e.symm).PosSemidef
  exact hA.submatrix e.symm

private lemma reindex_mpow {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) {A : Matrix d₁ d₁ ℂ} (hA : A.PosSemidef) (r : ℝ) :
    mpow (Matrix.reindex e e A) r = Matrix.reindex e e (mpow A r) := by
  let U := hA.1.eigenvectorUnitary
  let ev := hA.1.eigenvalues
  let V : Matrix.unitaryGroup d₂ ℂ := ⟨Matrix.reindex e e (U : Matrix d₁ d₁ ℂ), reindex_mem_unitary e U⟩
  have hspec := posSemidef_spectral hA
  have hdiag : Matrix.reindex e e (diagonal (fun i => (ev i : ℂ))) =
      diagonal (fun j => (ev (e.symm j) : ℂ)) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal]
  have hconj : ∀ (M : Matrix d₁ d₁ ℂ),
      Matrix.reindex e e ((U : Matrix d₁ d₁ ℂ) * M * (U : Matrix d₁ d₁ ℂ)ᴴ) =
        (V : Matrix d₂ d₂ ℂ) * Matrix.reindex e e M * (V : Matrix d₂ d₂ ℂ)ᴴ := by
    intro M
    have hUh : (V : Matrix d₂ d₂ ℂ)ᴴ = Matrix.reindex e e (U : Matrix d₁ d₁ ℂ)ᴴ := by
      ext i j; simp [V, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hUh, reindex_mul', reindex_mul']
  have hA' : Matrix.reindex e e A =
      (V : Matrix d₂ d₂ ℂ) * diagonal (fun j => (ev (e.symm j) : ℂ)) * (V : Matrix d₂ d₂ ℂ)ᴴ := by
    conv_lhs => rw [hspec, hconj, hdiag]
  have hm : Matrix.reindex e e (mpow A r) =
      (V : Matrix d₂ d₂ ℂ) * diagonal (fun j => ((ev (e.symm j) ^ r : ℝ) : ℂ)) * (V : Matrix d₂ d₂ ℂ)ᴴ := by
    conv_lhs => rw [hspec, mpow_eq_conj, hconj]
    congr 2
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal]
    rfl
  rw [hA', mpow_eq_conj, hm]

private lemma araki_lieb_thirring {d : Type} [Fintype d] [DecidableEq d]
    {σ Z : Matrix d d ℂ} (hσ : σ.PosSemidef) (hZ : Z.PosSemidef) {p : ℝ} (hp : 1 < p) :
    (mpow (mpow σ (1 / (2 * p)) * Z * mpow σ (1 / (2 * p))) p).trace.re ≤
      (σ * mpow Z p).trace.re := by
  let e := Fintype.equivFin d
  have hσ' := reindex_posSemidef e hσ
  have hZ' := reindex_posSemidef e hZ
  have hfin := araki_lieb_thirring_fin hσ' hZ' hp
  have htr : ∀ M : Matrix d d ℂ, (Matrix.reindex e e M).trace = M.trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => M i i)
  have hLHS : Matrix.reindex e e (mpow (mpow σ (1 / (2 * p)) * Z * mpow σ (1 / (2 * p))) p) =
      mpow (mpow (Matrix.reindex e e σ) (1 / (2 * p)) * Matrix.reindex e e Z *
        mpow (Matrix.reindex e e σ) (1 / (2 * p))) p := by
    have hinner := Matrix.PosSemidef.mul_mul_conjTranspose_same hZ (mpow σ (1 / (2 * p)))
    rw [(mpow_posSemidef hσ (1 / (2 * p))).1.eq] at hinner
    rw [← reindex_mpow e hinner, reindex_mul', reindex_mul', reindex_mpow e hσ]
  have hRHS : Matrix.reindex e e (σ * mpow Z p) =
      Matrix.reindex e e σ * mpow (Matrix.reindex e e Z) p := by
    rw [reindex_mul', reindex_mpow e hZ]
  rw [← htr (mpow (mpow σ (1 / (2 * p)) * Z * mpow σ (1 / (2 * p))) p), hLHS,
      ← htr (σ * mpow Z p), hRHS]
  exact hfin

private lemma trace_mul_nonneg_of_posSemidef {d : Type} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U := hA.1.eigenvectorUnitary
  let ev := hA.1.eigenvalues
  have htr : (A * B).trace =
      (diagonal (fun i => (ev i : ℂ)) * ((U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ))).trace := by
    calc (A * B).trace
      _ = ((U : Matrix d d ℂ) * (diagonal (fun i => (ev i : ℂ)) * ((U : Matrix d d ℂ)ᴴ * B))).trace := by
          dsimp [U, ev]
          conv_lhs => rw [posSemidef_spectral hA]
          simp only [Matrix.mul_assoc]
      _ = ((diagonal (fun i => (ev i : ℂ)) * ((U : Matrix d d ℂ)ᴴ * B)) * (U : Matrix d d ℂ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (diagonal (fun i => (ev i : ℂ)) * ((U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ))).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr]
  have hdiag : (diagonal (fun i => (ev i : ℂ)) * ((U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ))).trace =
      ∑ i : d, (ev i : ℂ) * ((U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ)) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  rw [hdiag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hBU : ((U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ)).PosSemidef := by
    have heq : (U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ) =
        (U : Matrix d d ℂ)ᴴ * B * ((U : Matrix d d ℂ)ᴴ)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [heq]; exact hB.mul_mul_conjTranspose_same _
  have hdiag_i : 0 ≤ (((U : Matrix d d ℂ)ᴴ * B * (U : Matrix d d ℂ)) i i).re := by
    have h0 := hBU.diag_nonneg (i := i)
    exact (Complex.le_def.mp h0).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hA.eigenvalues_nonneg i) hdiag_i

private lemma trace_le_of_posSemidef_sub {d : Type} [Fintype d] [DecidableEq d]
    {σ A B : Matrix d d ℂ} (hσ : σ.PosSemidef) (hBA : (B - A).PosSemidef) :
    (σ * A).trace.re ≤ (σ * B).trace.re := by
  have h := trace_mul_nonneg_of_posSemidef hσ hBA
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

private lemma posSemidef_mpow_le_smul {d : Type} [Fintype d] [DecidableEq d]
    {Z : Matrix d d ℂ} (hZ : Z.PosSemidef) {l p : ℝ} (_hl : 0 ≤ l) (hp : 1 < p)
    (hdom : (l • 1 - Z).PosSemidef) :
    (l ^ (p - 1) • Z - mpow Z p).PosSemidef := by
  let U := hZ.1.eigenvectorUnitary
  let ev := hZ.1.eigenvalues
  have hle : ∀ i : d, ev i ≤ l := by
    intro i
    have hconj : ((U : Matrix d d ℂ)ᴴ * (l • 1 - Z) * (U : Matrix d d ℂ)).PosSemidef := by
      have heq : (U : Matrix d d ℂ)ᴴ * (l • 1 - Z) * (U : Matrix d d ℂ) =
          (U : Matrix d d ℂ)ᴴ * (l • 1 - Z) * ((U : Matrix d d ℂ)ᴴ)ᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [heq]; exact hdom.mul_mul_conjTranspose_same _
    have hdiag : (U : Matrix d d ℂ)ᴴ * (l • 1 - Z) * (U : Matrix d d ℂ) =
        diagonal (fun j => ((l - ev j : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        unitary_conjTranspose_mul]
      conv_lhs => rhs; lhs; rw [posSemidef_spectral hZ]
      simp only [Matrix.mul_assoc]
      rw [unitary_conjTranspose_mul, Matrix.mul_one]
      have hL : (U : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * diagonal fun i => (ev i : ℂ)) =
          diagonal fun i => (ev i : ℂ) := by
        rw [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
      rw [hL]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal, Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
      · simp [Matrix.diagonal, hab]
    rw [hdiag, Matrix.posSemidef_diagonal_iff] at hconj
    have h0 := (Complex.le_def.mp (hconj i)).1
    simp only [Complex.ofReal_re, Complex.zero_re] at h0
    linarith
  have hdiff : l ^ (p - 1) • Z - mpow Z p =
      (U : Matrix d d ℂ) * diagonal (fun i => ((l ^ (p - 1) * ev i - ev i ^ p : ℝ) : ℂ)) *
        (U : Matrix d d ℂ)ᴴ := by
    dsimp [U, ev]
    conv_lhs => rw [posSemidef_spectral hZ, mpow_eq_conj]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hab]
  rw [hdiff]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.zero_le_real]
  have hev := hZ.eigenvalues_nonneg i
  by_cases h0 : ev i = 0
  · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < ev i := lt_of_le_of_ne hev (Ne.symm h0)
    have hp1 : 0 ≤ p - 1 := by linarith
    have hpow_eq : ev i ^ p = ev i ^ (p - 1) * ev i := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    rw [hpow_eq]
    have hle1 : ev i ^ (p - 1) ≤ l ^ (p - 1) := Real.rpow_le_rpow hev (hle i) hp1
    have hmul := mul_nonneg (sub_nonneg.mpr hle1) hev
    linarith

private lemma trace_mul_le_holder {d : Type} [Fintype d] [DecidableEq d]
    {B H : Matrix d d ℂ} (hB : B.PosSemidef) (hH : H.PosSemidef) {p : ℝ} (hp : 1 < p) :
    (B * H).trace.re ≤
      (mpow B (p / (p - 1))).trace.re ^ ((p - 1) / p) * (mpow H p).trace.re ^ (1 / p) := by
  let U := hB.1.eigenvectorUnitary
  let V := hH.1.eigenvectorUnitary
  let dv := hB.1.eigenvalues
  let ev := hH.1.eigenvalues
  let W : Matrix d d ℂ := (U : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ)
  have hW_mul : W * Wᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (U : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ) * ((V : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ))
      _ = (U : Matrix d d ℂ)ᴴ * ((V : Matrix d d ℂ) * (V : Matrix d d ℂ)ᴴ) * (U : Matrix d d ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul U
  have hW_mul' : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) * ((U : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ))
      _ = (V : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) * (V : Matrix d d ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ) := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul V
  let P : d → d → ℝ := fun i j => ‖W i j‖ ^ 2
  have hP_nn : ∀ i j, 0 ≤ P i j := fun i j => sq_nonneg _
  have hP_row : ∀ i, ∑ j : d, P i j = 1 := by
    intro i
    have h := congrFun (congrFun hW_mul i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have heq : (∑ j : d, (P i j : ℂ)) = ∑ j : d, W i j * Wᴴ j i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [P]
      change _ = W i j * starRingEnd ℂ (W i j)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re heq
    rw [h] at hre
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hP_col : ∀ j, ∑ i : d, P i j = 1 := by
    intro j
    have h := congrFun (congrFun hW_mul' j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have heq : (∑ i : d, (P i j : ℂ)) = ∑ i : d, Wᴴ j i * W i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [P]
      change _ = starRingEnd ℂ (W i j) * W i j
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re heq
    rw [h] at hre
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have htr_eq : (B * H).trace.re = ∑ x : d × d, dv x.1 * ev x.2 * P x.1 x.2 := by
    have h1 : (B * H).trace = (diagonal (fun i => (dv i : ℂ)) * W *
        diagonal (fun j => (ev j : ℂ)) * Wᴴ).trace := by
      calc (B * H).trace
        _ = ((U : Matrix d d ℂ) * ((diagonal (fun i => (dv i : ℂ)) * (U : Matrix d d ℂ)ᴴ) *
              ((V : Matrix d d ℂ) * diagonal (fun j => (ev j : ℂ)) * (V : Matrix d d ℂ)ᴴ))).trace := by
            dsimp [U, V, dv, ev]
            conv_lhs => rw [posSemidef_spectral hB, posSemidef_spectral hH]
            simp only [Matrix.mul_assoc]
        _ = (((diagonal (fun i => (dv i : ℂ)) * (U : Matrix d d ℂ)ᴴ) *
              ((V : Matrix d d ℂ) * diagonal (fun j => (ev j : ℂ)) * (V : Matrix d d ℂ)ᴴ)) *
              (U : Matrix d d ℂ)).trace := Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => (dv i : ℂ)) * W * diagonal (fun j => (ev j : ℂ)) * Wᴴ).trace := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1]
    have h2 : (diagonal (fun i => (dv i : ℂ)) * W * diagonal (fun j => (ev j : ℂ)) * Wᴴ).trace =
        ∑ i : d, ∑ j : d, ((dv i * ev j * P i j : ℝ) : ℂ) := by
      have hmul3 : (diagonal (fun i => (dv i : ℂ)) * W * diagonal (fun j => (ev j : ℂ))) =
          Matrix.of (fun i j => (dv i : ℂ) * W i j * (ev j : ℂ)) := by
        ext i j; simp [Matrix.mul_apply, Matrix.diagonal]
      rw [hmul3]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [P]
      have hmul : W i j * (starRingEnd ℂ) (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      calc (dv i : ℂ) * W i j * (ev j : ℂ) * (starRingEnd ℂ) (W i j)
        _ = (dv i : ℂ) * (ev j : ℂ) * (W i j * (starRingEnd ℂ) (W i j)) := by ring
        _ = (dv i : ℂ) * (ev j : ℂ) * ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
        _ = (dv i : ℂ) * (ev j : ℂ) * ((‖W i j‖ : ℂ) ^ 2) := by push_cast; rfl
    rw [h2, Complex.re_sum]
    simp only [Complex.re_sum, Complex.ofReal_re]
    rw [Fintype.sum_prod_type]
  let q : ℝ := p / (p - 1)
  have hp1_pos : 0 < p - 1 := by linarith
  have hp_pos : 0 < p := by linarith
  have hq_conj : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [q]
      rw [one_lt_div hp1_pos]
      linarith
    · dsimp [q]
      field_simp [hp1_pos.ne', hp_pos.ne']
      ring
  have hq_pos : 0 < q := hq_conj.pos
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (d × d))
    (fun x => dv x.1 * P x.1 x.2 ^ (1 / q))
    (fun x => ev x.2 * P x.1 x.2 ^ (1 / p)) hq_conj
  have hlhs : (∑ x : d × d, (dv x.1 * P x.1 x.2 ^ (1 / q)) * (ev x.2 * P x.1 x.2 ^ (1 / p))) =
      (B * H).trace.re := by
    rw [htr_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : P x.1 x.2 = 0
    · simp [h0, Real.zero_rpow (inv_ne_zero hq_pos.ne'), Real.zero_rpow (inv_ne_zero hp_pos.ne')]
    · have hpos : 0 < P x.1 x.2 := lt_of_le_of_ne (hP_nn x.1 x.2) (Ne.symm h0)
      have hqp : 1 / q + 1 / p = 1 := by simpa only [one_div] using hq_conj.inv_add_inv_eq_one
      calc (dv x.1 * P x.1 x.2 ^ (1 / q)) * (ev x.2 * P x.1 x.2 ^ (1 / p))
        _ = dv x.1 * ev x.2 * (P x.1 x.2 ^ (1 / q) * P x.1 x.2 ^ (1 / p)) := by ring
        _ = dv x.1 * ev x.2 * P x.1 x.2 ^ (1 / q + 1 / p) := by rw [Real.rpow_add hpos]
        _ = dv x.1 * ev x.2 * P x.1 x.2 := by rw [hqp, Real.rpow_one]
  have hrhs1 : (∑ x : d × d, |dv x.1 * P x.1 x.2 ^ (1 / q)| ^ q) = (mpow B q).trace.re := by
    have htrB : (mpow B q).trace.re = ∑ i : d, dv i ^ q := by
      dsimp [dv]
      conv_lhs => rw [posSemidef_spectral hB, mpow_eq_conj, Matrix.trace_mul_cycle]
      rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      simp
    rw [htrB, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : ∀ j, 0 ≤ dv i * P i j ^ (1 / q) := fun j =>
      mul_nonneg (hB.eigenvalues_nonneg i) (Real.rpow_nonneg (hP_nn i j) _)
    calc ∑ j : d, |dv i * P i j ^ (1 / q)| ^ q
      _ = ∑ j : d, (dv i * P i j ^ (1 / q)) ^ q := by
          refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hnn j)]
      _ = ∑ j : d, dv i ^ q * P i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.mul_rpow (hB.eigenvalues_nonneg i) (Real.rpow_nonneg (hP_nn i j) _),
            ← Real.rpow_mul (hP_nn i j), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ = dv i ^ q * ∑ j : d, P i j := (Finset.mul_sum _ _ _).symm
      _ = dv i ^ q := by rw [hP_row i, mul_one]
  have hrhs2 : (∑ x : d × d, |ev x.2 * P x.1 x.2 ^ (1 / p)| ^ p) = (mpow H p).trace.re := by
    have htrH : (mpow H p).trace.re = ∑ j : d, ev j ^ p := by
      dsimp [ev]
      conv_lhs => rw [posSemidef_spectral hH, mpow_eq_conj, Matrix.trace_mul_cycle]
      rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
      simp
    rw [htrH, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnn : ∀ i, 0 ≤ ev j * P i j ^ (1 / p) := fun i =>
      mul_nonneg (hH.eigenvalues_nonneg j) (Real.rpow_nonneg (hP_nn i j) _)
    calc ∑ i : d, |ev j * P i j ^ (1 / p)| ^ p
      _ = ∑ i : d, (ev j * P i j ^ (1 / p)) ^ p := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hnn i)]
      _ = ∑ i : d, ev j ^ p * P i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.mul_rpow (hH.eigenvalues_nonneg j) (Real.rpow_nonneg (hP_nn i j) _),
            ← Real.rpow_mul (hP_nn i j), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ = ev j ^ p * ∑ i : d, P i j := (Finset.mul_sum _ _ _).symm
      _ = ev j ^ p := by rw [hP_col j, mul_one]
  rw [hlhs, hrhs1, hrhs2] at hholder
  have hexp : 1 / q = (p - 1) / p := by
    dsimp [q]; field_simp [hp1_pos.ne', hp_pos.ne']
  rwa [hexp] at hholder

private lemma sqrt_trace_mul_conjTranspose_sum_le {α β ι : Type}
    [Fintype α] [Fintype β] [Fintype ι] (C : ι → Matrix α β ℂ) :
    Real.sqrt (((∑ i, C i) * (∑ i, C i)ᴴ).trace.re) ≤
      ∑ i, Real.sqrt ((C i * (C i)ᴴ).trace.re) := by
  let flatten : Matrix α β ℂ → EuclideanSpace ℂ (α × β) :=
    fun M => WithLp.toLp 2 (fun x => M x.1 x.2)
  have hnorm : ∀ M : Matrix α β ℂ, ‖flatten M‖ = Real.sqrt ((M * Mᴴ).trace.re) := by
    intro M
    have hsq : ‖flatten M‖ ^ 2 = (M * Mᴴ).trace.re := by
      rw [PiLp.norm_sq_eq_of_L2]
      have htr : (M * Mᴴ).trace.re = ∑ x : α × β, ‖M x.1 x.2‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Complex.re_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        change (M a b * starRingEnd ℂ (M a b)).re = ‖M (a, b).1 (a, b).2‖ ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [htr]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hflat_sum : flatten (∑ i, C i) = ∑ i, flatten (C i) := by
    ext x
    change (∑ i, C i) x.1 x.2 = (∑ i, flatten (C i)).ofLp x
    rw [Matrix.sum_apply]
    simp [flatten]
  rw [← hnorm (∑ i, C i), hflat_sum]
  calc ‖∑ i, flatten (C i)‖
    _ ≤ ∑ i, ‖flatten (C i)‖ := norm_sum_le _ _
    _ = ∑ i, Real.sqrt ((C i * (C i)ᴴ).trace.re) := Finset.sum_congr rfl fun i _ => hnorm (C i)

/-! ## Chunk 2: mpow algebra, kronFun, Choi/tensorPow/idTensor, and positivity/support -/

private lemma posSemidef_mul_conjTranspose_same' {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) : (M * Mᴴ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  rwa [Matrix.conjTranspose_conjTranspose] at h

private lemma mpow_add_nz {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₁₂ : r₁ + r₂ ≠ 0) :
    mpow H (r₁ + r₂) = mpow H r₁ * mpow H r₂ := by
  conv_lhs => rw [posSemidef_spectral hH, mpow_eq_conj]
  conv_rhs =>
    lhs; rw [posSemidef_spectral hH, mpow_eq_conj]
  conv_rhs =>
    rhs; rw [posSemidef_spectral hH, mpow_eq_conj]
  rw [conj_unitary_mul]
  congr 2; congr 1; ext i
  by_cases h0 : hH.1.eigenvalues i = 0
  · simp [h0, Real.zero_rpow hr₁, Real.zero_rpow hr₂, Real.zero_rpow hr₁₂]
  · have hpos : 0 < hH.1.eigenvalues i := lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm h0)
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]

private lemma mpow_mul' {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) (r₁ r₂ : ℝ) :
    mpow (mpow H r₁) r₂ = mpow H (r₁ * r₂) := by
  conv_lhs => rw [posSemidef_spectral hH, mpow_eq_conj, mpow_eq_conj]
  conv_rhs => rw [posSemidef_spectral hH, mpow_eq_conj]
  congr 2; congr 1; ext i; congr 1
  exact (Real.rpow_mul (hH.eigenvalues_nonneg i) r₁ r₂).symm

private lemma mpow_smul_nonneg {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) {c : ℝ} (hc : 0 ≤ c) {r : ℝ} (_hr : r ≠ 0) :
    mpow (c • H) r = c ^ r • mpow H r := by
  let U := hH.1.eigenvectorUnitary
  let ev := hH.1.eigenvalues
  have hcH : c • H = (U : Matrix d d ℂ) * diagonal (fun i => ((c * ev i : ℝ) : ℂ)) *
      (U : Matrix d d ℂ)ᴴ := by
    dsimp [U, ev]
    conv_lhs => rw [posSemidef_spectral hH]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hab]
  have hdiag_real : ∀ (v : d → ℝ) (f : ℝ → ℝ),
      cfc f ((U : Matrix d d ℂ) * diagonal (fun i => (v i : ℂ)) * (U : Matrix d d ℂ)ᴴ) =
        (U : Matrix d d ℂ) * diagonal (fun i => (f (v i) : ℂ)) * (U : Matrix d d ℂ)ᴴ :=
    fun v f => cfc_conj_unitary U v f
  dsimp [mpow]
  rw [hcH, hdiag_real (fun i => c * ev i) (fun x => x ^ r)]
  conv_rhs => rw [posSemidef_spectral hH]
  rw [hdiag_real ev (fun x => x ^ r), ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Complex.real_smul]
    rw [← Complex.ofReal_mul, Real.mul_rpow hc (hH.eigenvalues_nonneg a)]
  · simp [Matrix.diagonal_apply_ne _ hab]

private lemma mpow_one_eq {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) : mpow H 1 = H := by
  conv_lhs => rw [posSemidef_spectral hH, mpow_eq_conj]
  conv_rhs => rw [posSemidef_spectral hH]
  congr 2; congr 1; ext i; simp

private lemma msqrt_eq_mpow_half {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) : msqrt H = mpow H (1 / 2) := by
  conv_lhs => rw [posSemidef_spectral hH]
  conv_rhs => rw [posSemidef_spectral hH, mpow_eq_conj]
  dsimp [msqrt]
  rw [cfc_conj_unitary]
  congr 2; congr 1; ext i; congr 1
  exact Real.sqrt_eq_rpow _

private lemma mpow_neg_half_proj {d : Type} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.PosSemidef) :
    let P := mpow H (-1 / 2) * H * mpow H (-1 / 2)
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  intro P
  let U := hH.1.eigenvectorUnitary
  let ev := hH.1.eigenvalues
  have hP_eq : P = (U : Matrix d d ℂ) * diagonal (fun i => if ev i = 0 then (0 : ℂ) else 1) *
      (U : Matrix d d ℂ)ᴴ := by
    dsimp [P, U, ev]
    conv_lhs =>
      rw [posSemidef_spectral hH, mpow_eq_conj, conj_unitary_mul, conj_unitary_mul]
    congr 2; congr 1; ext i
    by_cases h0 : hH.1.eigenvalues i = 0
    · simp [h0, Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    · have hpos : 0 < hH.1.eigenvalues i := lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm h0)
      rw [if_neg h0, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hreal : hH.1.eigenvalues i ^ (-1 / 2 : ℝ) * hH.1.eigenvalues i *
          hH.1.eigenvalues i ^ (-1 / 2 : ℝ) = 1 := by
        rw [mul_comm (hH.1.eigenvalues i ^ (-1 / 2 : ℝ)) (hH.1.eigenvalues i), mul_assoc,
          ← Real.rpow_add hpos]
        have hexp : (-1 / 2 : ℝ) + -1 / 2 = -1 := by ring
        rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hpos.ne']
      rw [hreal, Complex.ofReal_one]
  rw [hP_eq]
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp
  · have h1m : 1 - (U : Matrix d d ℂ) * diagonal (fun i => if ev i = 0 then (0 : ℂ) else 1) *
        (U : Matrix d d ℂ)ᴴ =
        (U : Matrix d d ℂ) * diagonal (fun i => if ev i = 0 then (1 : ℂ) else 0) *
          (U : Matrix d d ℂ)ᴴ := by
      have h1U : (1 : Matrix d d ℂ) = (U : Matrix d d ℂ) * (1 : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ := by
        rw [Matrix.mul_one, unitary_mul_conjTranspose]
      conv_lhs => lhs; rw [h1U]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        split_ifs <;> ring
      · simp [Matrix.sub_apply, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    rw [h1m]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; split_ifs <;> simp

private lemma posSemidef_norm_sub_self {d : Type} [Fintype d] [DecidableEq d]
    [Nonempty d] {K : Matrix d d ℂ} (hK : K.PosSemidef) :
    (‖K‖ • (1 : Matrix d d ℂ) - K).PosSemidef := by
  let U := hK.1.eigenvectorUnitary
  let ev := hK.1.eigenvalues
  have hneF : (Finset.univ : Finset d).Nonempty := Finset.univ_nonempty
  have hnorm : ‖K‖ = Finset.univ.sup' hneF ev := by
    conv_lhs => rw [posSemidef_spectral hK]
    rw [norm_conj_unitary_eq, norm_diagonal_nonneg _ (fun i => hK.eigenvalues_nonneg i) hneF]
  have hdiff : ‖K‖ • (1 : Matrix d d ℂ) - K =
      (U : Matrix d d ℂ) * diagonal (fun i => ((‖K‖ - ev i : ℝ) : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
    dsimp [U, ev]
    have h1U : (1 : Matrix d d ℂ) = (U : Matrix d d ℂ) * (1 : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ := by
      rw [Matrix.mul_one, unitary_mul_conjTranspose]
    conv_lhs =>
      lhs; rhs; rw [h1U]
    conv_lhs => rhs; rw [posSemidef_spectral hK]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hab]
  rw [hdiff]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.zero_le_real, hnorm]
  exact sub_nonneg.mpr (Finset.le_sup' ev (Finset.mem_univ i))

private lemma trace_mul_le_norm_msqrt {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {R K : Matrix d d ℂ} (hR : R.PosSemidef) (hR_tr : R.trace = 1) (hK : K.PosSemidef) :
    (R * K).trace.re ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (msqrt K)‖ ^ 2 := by
  have hle := trace_le_of_posSemidef_sub hR (posSemidef_norm_sub_self hK)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hR_tr, Complex.real_smul,
    mul_one, Complex.ofReal_re] at hle
  have hsq : K = msqrt K * (msqrt K)ᴴ := by
    have hms := mpow_posSemidef hK (1 / 2)
    rw [← msqrt_eq_mpow_half hK] at hms
    rw [hms.1.eq, msqrt_eq_mpow_half hK, ← mpow_add_nz hK (by norm_num) (by norm_num) (by norm_num)]
    norm_num; exact (mpow_one_eq hK).symm
  have hnorm_sq : ‖K‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (msqrt K)‖ ^ 2 := by
    conv_lhs => rw [hsq]
    have hm_eq : msqrt K * (msqrt K)ᴴ = (msqrt K)ᴴᴴ * (msqrt K)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hm_eq]
    change ‖star (msqrt K)ᴴ * (msqrt K)ᴴ‖ = _
    rw [CStarRing.norm_star_mul_self]
    change ‖star (msqrt K)‖ * ‖star (msqrt K)‖ = _
    rw [norm_star, ← sq]
    have hclm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (msqrt K)‖ = ‖msqrt K‖ := by
      rw [Matrix.l2_opNorm_def]; rfl
    rw [hclm]
  rwa [← hnorm_sq]

private def kronFun {m : ℕ} {β : Type} (M : Fin m → Matrix β β ℂ) :
    Matrix (Fin m → β) (Fin m → β) ℂ :=
  Matrix.of fun x y => ∏ s : Fin m, M s (x s) (y s)

private lemma kronFun_mul {m : ℕ} {β : Type} [Fintype β]
    (A B : Fin m → Matrix β β ℂ) :
    kronFun A * kronFun B = kronFun (fun s => A s * B s) := by
  ext x y
  simp only [kronFun, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun s z => A s (x s) z * B s z (y s))).symm

private lemma kronFun_one {m : ℕ} {β : Type} [DecidableEq β] :
    kronFun (fun _ : Fin m => (1 : Matrix β β ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [kronFun, Matrix.one_apply]
  · rw [Matrix.one_apply_ne h]
    have hne : ∃ s : Fin m, x s ≠ y s := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hne with ⟨s, hs⟩
    dsimp [kronFun]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne hs)

private lemma kronFun_conjTranspose {m : ℕ} {β : Type}
    (A : Fin m → Matrix β β ℂ) :
    (kronFun A)ᴴ = kronFun (fun s => (A s)ᴴ) := by
  ext x y
  simp [kronFun, Matrix.conjTranspose_apply, star_prod]

private lemma kronFun_sum {m : ℕ} {β ι : Type} [Fintype ι]
    (X : ι → Matrix β β ℂ) :
    kronFun (fun _ : Fin m => ∑ i : ι, X i) =
      ∑ I : Fin m → ι, kronFun (fun s => X (I s)) := by
  ext x y
  simp only [kronFun, Matrix.sum_apply, Matrix.of_apply]
  exact Fintype.prod_sum (fun s i => X i (x s) (y s))

private lemma kronFun_diagonal {m : ℕ} {β : Type} [DecidableEq β]
    (d : Fin m → β → ℂ) :
    kronFun (fun s => diagonal (d s)) = diagonal (fun x => ∏ s : Fin m, d s (x s)) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [kronFun, Matrix.diagonal]
  · rw [Matrix.diagonal_apply_ne _ h]
    have hne : ∃ s : Fin m, x s ≠ y s := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hne with ⟨s, hs⟩
    dsimp [kronFun]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.diagonal_apply_ne _ hs)

private lemma kronFun_unitary {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (U : Fin m → Matrix.unitaryGroup β ℂ) :
    kronFun (fun s => (U s : Matrix β β ℂ)) ∈ Matrix.unitaryGroup (Fin m → β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change kronFun (fun s => (U s : Matrix β β ℂ)) * (kronFun (fun s => (U s : Matrix β β ℂ)))ᴴ = 1
  rw [kronFun_conjTranspose, kronFun_mul]
  have h1 : (fun s => (U s : Matrix β β ℂ) * (U s : Matrix β β ℂ)ᴴ) = fun _ => 1 := by
    ext s i j; rw [unitary_mul_conjTranspose]
  rw [h1, kronFun_one]

private lemma kronFun_posSemidef {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    {A : Fin m → Matrix β β ℂ} (hA : ∀ s, (A s).PosSemidef) :
    (kronFun A).PosSemidef := by
  let U : Fin m → Matrix.unitaryGroup β ℂ := fun s => (hA s).1.eigenvectorUnitary
  let ev : Fin m → β → ℝ := fun s => (hA s).1.eigenvalues
  let W : Matrix.unitaryGroup (Fin m → β) ℂ := ⟨kronFun (fun s => (U s : Matrix β β ℂ)), kronFun_unitary U⟩
  have hspec : kronFun A = (W : Matrix (Fin m → β) (Fin m → β) ℂ) *
      diagonal (fun x => ((∏ s, ev s (x s) : ℝ) : ℂ)) *
      (W : Matrix (Fin m → β) (Fin m → β) ℂ)ᴴ := by
    have hA_eq : A = fun s => (U s : Matrix β β ℂ) * diagonal (fun i => (ev s i : ℂ)) *
        (U s : Matrix β β ℂ)ᴴ := by
      funext s; exact posSemidef_spectral (hA s)
    conv_lhs => rw [hA_eq]
    rw [← kronFun_mul, ← kronFun_mul, kronFun_conjTranspose, kronFun_diagonal]
    congr 2; congr 1; ext x; push_cast; rfl
  rw [hspec]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro x
  exact Complex.zero_le_real.mpr (Finset.prod_nonneg fun s _ => (hA s).eigenvalues_nonneg (x s))

private lemma prod_sub_prod_eq : ∀ {m : ℕ} (f g : Fin m → ℂ),
    (∏ s : Fin m, g s) - (∏ s : Fin m, f s) =
      ∑ r : Fin m, ∏ s : Fin m, (if s.1 < r.1 then f s else if s = r then g s - f s else g s)
  | 0, _, _ => by simp
  | m + 1, f, g => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    let f' : Fin m → ℂ := fun s => f s.castSucc
    let g' : Fin m → ℂ := fun s => g s.castSucc
    have ih' := prod_sub_prod_eq f' g'
    have hsplit : (∏ s : Fin m, g' s) * g (Fin.last m) - (∏ s : Fin m, f' s) * f (Fin.last m) =
        ((∏ s : Fin m, g' s) - (∏ s : Fin m, f' s)) * g (Fin.last m) +
          (∏ s : Fin m, f' s) * (g (Fin.last m) - f (Fin.last m)) := by ring
    rw [hsplit, ih', Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        simp [f', g', Fin.castSucc_inj]
      · have hne : (Fin.last m) ≠ r.castSucc := Fin.ne_of_gt r.castSucc_lt_last
        simp [hne]
    · rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        simp [f', s.is_lt]
      · simp

private lemma kronFun_posSemidef_le {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    {A B : Fin m → Matrix β β ℂ} (hA : ∀ s, (A s).PosSemidef) (hBA : ∀ s, (B s - A s).PosSemidef) :
    (kronFun B - kronFun A).PosSemidef := by
  have hB : ∀ s, (B s).PosSemidef := fun s => by
    have hsum : B s = A s + (B s - A s) := by abel
    rw [hsum]; exact (hA s).add (hBA s)
  have hmat : kronFun B - kronFun A =
      ∑ r : Fin m, kronFun (fun s => if s.1 < r.1 then A s else if s = r then B s - A s else B s) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.sum_apply, kronFun, Matrix.of_apply]
    rw [prod_sub_prod_eq (fun s => A s (x s) (y s)) (fun s => B s (x s) (y s))]
    refine Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [hmat]
  suffices ∀ (S : Finset (Fin m)),
      (∑ r ∈ S, kronFun (fun s => if s.1 < r.1 then A s else if s = r then B s - A s else B s)).PosSemidef from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert r S hr ihS =>
    rw [Finset.sum_insert hr]
    refine (kronFun_posSemidef fun s => ?_).add ihS
    split_ifs
    · exact hA s
    · exact hBA s
    · exact hB s

private lemma kronFun_mpow {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    {A : Fin m → Matrix β β ℂ} (hA : ∀ s, (A s).PosSemidef) (r : ℝ) :
    mpow (kronFun A) r = kronFun (fun s => mpow (A s) r) := by
  let U : Fin m → Matrix.unitaryGroup β ℂ := fun s => (hA s).1.eigenvectorUnitary
  let ev : Fin m → β → ℝ := fun s => (hA s).1.eigenvalues
  let W : Matrix.unitaryGroup (Fin m → β) ℂ := ⟨kronFun (fun s => (U s : Matrix β β ℂ)), kronFun_unitary U⟩
  have hspec : kronFun A = (W : Matrix (Fin m → β) (Fin m → β) ℂ) *
      diagonal (fun x => ((∏ s, ev s (x s) : ℝ) : ℂ)) *
      (W : Matrix (Fin m → β) (Fin m → β) ℂ)ᴴ := by
    have hA_eq : A = fun s => (U s : Matrix β β ℂ) * diagonal (fun i => (ev s i : ℂ)) *
        (U s : Matrix β β ℂ)ᴴ := by
      funext s; exact posSemidef_spectral (hA s)
    conv_lhs => rw [hA_eq]
    rw [← kronFun_mul, ← kronFun_mul, kronFun_conjTranspose, kronFun_diagonal]
    congr 2; congr 1; ext x; push_cast; rfl
  have hrhs : kronFun (fun s => mpow (A s) r) =
      (W : Matrix (Fin m → β) (Fin m → β) ℂ) *
        diagonal (fun x => (((∏ s, ev s (x s)) ^ r : ℝ) : ℂ)) *
        (W : Matrix (Fin m → β) (Fin m → β) ℂ)ᴴ := by
    have hm_eq : (fun s => mpow (A s) r) = fun s =>
        (U s : Matrix β β ℂ) * diagonal (fun i => ((ev s i ^ r : ℝ) : ℂ)) * (U s : Matrix β β ℂ)ᴴ := by
      funext s
      conv_lhs => rw [posSemidef_spectral (hA s), mpow_eq_conj]
    rw [hm_eq, ← kronFun_mul, ← kronFun_mul, kronFun_conjTranspose, kronFun_diagonal]
    congr 2; congr 1; ext x
    rw [← Complex.ofReal_prod]
    rw [Real.finsetProd_rpow Finset.univ (fun s => ev s (x s))
      (fun s _ => (hA s).eigenvalues_nonneg (x s)) r]
  rw [hspec, mpow_eq_conj, hrhs]

private lemma kronFun_norm_le {m : ℕ} {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {A : Fin m → Matrix β β ℂ} (hA : ∀ s, (A s).PosSemidef) :
    ‖kronFun A‖ ≤ ∏ s : Fin m, ‖A s‖ := by
  let U : Fin m → Matrix.unitaryGroup β ℂ := fun s => (hA s).1.eigenvectorUnitary
  let ev : Fin m → β → ℝ := fun s => (hA s).1.eigenvalues
  let W : Matrix.unitaryGroup (Fin m → β) ℂ := ⟨kronFun (fun s => (U s : Matrix β β ℂ)), kronFun_unitary U⟩
  have hspec : kronFun A = (W : Matrix (Fin m → β) (Fin m → β) ℂ) *
      diagonal (fun x => ((∏ s, ev s (x s) : ℝ) : ℂ)) *
      (W : Matrix (Fin m → β) (Fin m → β) ℂ)ᴴ := by
    have hA_eq : A = fun s => (U s : Matrix β β ℂ) * diagonal (fun i => (ev s i : ℂ)) *
        (U s : Matrix β β ℂ)ᴴ := by
      funext s; exact posSemidef_spectral (hA s)
    conv_lhs => rw [hA_eq]
    rw [← kronFun_mul, ← kronFun_mul, kronFun_conjTranspose, kronFun_diagonal]
    congr 2; congr 1; ext x; push_cast; rfl
  have hneB : (Finset.univ : Finset β).Nonempty := Finset.univ_nonempty
  have hneFB : (Finset.univ : Finset (Fin m → β)).Nonempty := Finset.univ_nonempty
  have hnormA : ∀ s, ‖A s‖ = Finset.univ.sup' hneB (ev s) := by
    intro s
    conv_lhs => rw [posSemidef_spectral (hA s)]
    rw [norm_conj_unitary_eq, norm_diagonal_nonneg _ (fun i => (hA s).eigenvalues_nonneg i) hneB]
  rw [hspec, norm_conj_unitary_eq, norm_diagonal_nonneg _
    (fun x => Finset.prod_nonneg fun s _ => (hA s).eigenvalues_nonneg (x s)) hneFB,
    Finset.sup'_le_iff]
  intro x _
  calc ∏ s : Fin m, ev s (x s)
    _ ≤ ∏ s : Fin m, ‖A s‖ := Finset.prod_le_prod
        (fun s _ => (hA s).eigenvalues_nonneg (x s))
        (fun s _ => by rw [hnormA s]; exact Finset.le_sup' (ev s) (Finset.mem_univ (x s)))

private lemma choiAB_posSemidef_of_CP {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {C : MatrixMap a b ℂ} (hC : C.IsCompletelyPositive) :
    (choiAB C).PosSemidef := by
  have hchoi : (choi C).PosSemidef := (MatrixMap.choi_PSD_iff_CP_map C).mp hC
  exact hchoi.submatrix Prod.swap

private lemma choiPow_posSemidef_of_CP {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {C : MatrixMap a b ℂ} (hC : C.IsCompletelyPositive) (n : ℕ) :
    (choiPow C n).PosSemidef := by
  let e : (Fin n → a × b) ≃ Idx a b n :=
    { toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
      invFun := fun q i => (q.1 i, q.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : choiPow C n = Matrix.reindex e e (kronFun (fun _ : Fin n => choiAB C)) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp [choiPow, prodChoi, kronFun, Matrix.reindex_apply, Matrix.submatrix_apply, e]
  rw [heq]
  exact reindex_posSemidef e (kronFun_posSemidef fun _ => choiAB_posSemidef_of_CP hC)

private lemma idTensor_pureState_eq {r α β : Type} [Fintype r] [DecidableEq r]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (E : MatrixMap α β ℂ) (ψ : r × α → ℂ) :
    let Mψ : Matrix (r × β) (α × β) ℂ := Matrix.of fun (u, y) (x, y') => if y = y' then ψ (u, x) else 0
    idTensor r E (pureState ψ) = Mψ * choiAB E * Mψᴴ := by
  intro Mψ
  ext ⟨u₁, y₁⟩ ⟨u₂, y₂⟩
  dsimp [idTensor]
  rw [MatrixMap.kron_def]
  simp only [MatrixMap.id, LinearMap.id_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Mψ, Matrix.of_apply]
  have hL : (∑ r₁ : r, ∑ r₂ : r, ∑ x₁ : α, ∑ x₂ : α,
      Matrix.single r₁ r₂ (1 : ℂ) u₁ u₂ * E (Matrix.single x₁ x₂ 1) y₁ y₂ * (ψ (r₁, x₁) * star (ψ (r₂, x₂)))) =
      ∑ x₁ : α, ∑ x₂ : α, ψ (u₁, x₁) * choiAB E (x₁, y₁) (x₂, y₂) * star (ψ (u₂, x₂)) := by
    have h1 : ∀ r₁ r₂ : r, (∑ x₁ : α, ∑ x₂ : α,
        Matrix.single r₁ r₂ (1 : ℂ) u₁ u₂ * E (Matrix.single x₁ x₂ 1) y₁ y₂ * (ψ (r₁, x₁) * star (ψ (r₂, x₂)))) =
        if r₁ = u₁ ∧ r₂ = u₂ then
          ∑ x₁ : α, ∑ x₂ : α, E (Matrix.single x₁ x₂ 1) y₁ y₂ * (ψ (u₁, x₁) * star (ψ (u₂, x₂)))
        else 0 := by
      intro r₁ r₂
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        simp [Matrix.single]
      · refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
        have hsing : Matrix.single r₁ r₂ (1 : ℂ) u₁ u₂ = 0 := by
          simp only [Matrix.single, Matrix.of_apply]
          rw [if_neg h]
        rw [hsing, zero_mul, zero_mul]
    simp_rw [h1]
    have : (∑ r₁ : r, ∑ r₂ : r, if r₁ = u₁ ∧ r₂ = u₂ then
        ∑ x₁ : α, ∑ x₂ : α, E (Matrix.single x₁ x₂ 1) y₁ y₂ * (ψ (u₁, x₁) * star (ψ (u₂, x₂))) else 0) =
        ∑ x₁ : α, ∑ x₂ : α, E (Matrix.single x₁ x₂ 1) y₁ y₂ * (ψ (u₁, x₁) * star (ψ (u₂, x₂))) := by
      rw [Finset.sum_eq_single u₁]
      · rw [Finset.sum_eq_single u₂]
        · simp
        · intro r₂ _ hr₂; simp [hr₂]
        · intro h; exact absurd (Finset.mem_univ u₂) h
      · intro r₁ _ hr₁; simp [hr₁]
      · intro h; exact absurd (Finset.mem_univ u₁) h
    rw [this]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    simp only [choiAB, choi, MatrixMap.choi_matrix, Matrix.of_apply]
    ring
  rw [hL]
  symm
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single y₂]
  · simp only [↓reduceIte]
    have hpt : ∀ f : α × β → ℂ, ∑ p : α × β, f p = ∑ a : α, ∑ b : β, f (a, b) :=
      fun f => Fintype.sum_prod_type f
    calc (∑ x : α, ∑ p : α × β, (if y₁ = p.2 then ψ (u₁, p.1) else 0) * choiAB E p (x, y₂) * star (ψ (u₂, x)))
      _ = ∑ x : α, ∑ x₁ : α, ∑ y₁' : β,
          (if y₁ = y₁' then ψ (u₁, x₁) else 0) * choiAB E (x₁, y₁') (x, y₂) * star (ψ (u₂, x)) :=
          Finset.sum_congr rfl fun x _ => hpt _
      _ = ∑ x₁ : α, ∑ x₂ : α, ∑ y₁' : β,
          (if y₁ = y₁' then ψ (u₁, x₁) else 0) * choiAB E (x₁, y₁') (x₂, y₂) * star (ψ (u₂, x₂)) :=
          Finset.sum_comm
      _ = ∑ x₁ : α, ∑ x₂ : α, ψ (u₁, x₁) * choiAB E (x₁, y₁) (x₂, y₂) * star (ψ (u₂, x₂)) := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single y₁]
          · simp
          · intro y₁' _ hy₁'; simp [hy₁'.symm]
          · intro h; exact absurd (Finset.mem_univ y₁) h
  · intro y₂' _ hy₂'
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [hy₂'.symm]
  · intro h; exact absurd (Finset.mem_univ y₂) h

private lemma choiAB_tensorPow_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (C : MatrixMap a b ℂ) (m : ℕ) :
    choiAB (tensorPow C m) = choiPow C m := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [choiAB, choi, tensorPow, choiPow, prodChoi, Matrix.of_apply]
  rw [MatrixMap.map_choi_inv]
  rfl

/-! ## Chunk 3a: Domination, positivity/support, and tensor-power additivity -/

private lemma posSemidef_of_isHermitian_re_nonneg {d : Type} [Fintype d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hre : ∀ v : d → ℂ, 0 ≤ (star v ⬝ᵥ H *ᵥ v).re) : H.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => Complex.le_def.mpr ⟨hre v, ?_⟩⟩
  have hconj : starRingEnd ℂ (star v ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change star (star (v j)) * (star (H j i) * star (v i)) = star (v i) * (H i j * v j)
    rw [star_star, hH.apply i j]
    ring
  exact (Complex.conj_eq_iff_im.mp hconj).symm

private lemma posSemidef_choiPow_dom_of_hsum_hdom {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {N M : MatrixMap a b ℂ} (hN : IsCPTP N) (hM : IsCPTP M)
    {k : ℕ} {ι : Type} [Fintype ι]
    (X : ι → Matrix (Idx a b k) (Idx a b k) ℂ) (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i)
    (hsum : ∑ i, X i = msqrt (choiPow N k))
    (hdom : ∀ i, (lam i • choiPow M k - X i * (X i)ᴴ).PosSemidef) :
    let C : ℝ := ((Fintype.card ι : ℝ) + 1) * (∑ i, lam i) + 1
    0 < C ∧ (C • choiPow M k - choiPow N k).PosSemidef := by
  intro C
  have hlam_sum_nn : 0 ≤ ∑ i : ι, lam i := Finset.sum_nonneg fun i _ => (hlam i).le
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨hC_pos, ?_⟩
  have hN_psd : (choiPow N k).PosSemidef := choiPow_posSemidef_of_CP hN.1 k
  have hM_psd : (choiPow M k).PosSemidef := choiPow_posSemidef_of_CP hM.1 k
  have hms_psd : (msqrt (choiPow N k)).PosSemidef := by
    rw [msqrt_eq_mpow_half hN_psd]; exact mpow_posSemidef hN_psd (1 / 2)
  have hN_sq : choiPow N k = (∑ i, X i) * (∑ i, X i)ᴴ := by
    rw [hsum, hms_psd.1.eq, msqrt_eq_mpow_half hN_psd,
      ← mpow_add_nz hN_psd (by norm_num) (by norm_num) (by norm_num)]
    norm_num; exact (mpow_one_eq hN_psd).symm
  have hsum_psd : (∑ i : ι, X i * (X i)ᴴ).PosSemidef :=
    Finset.sum_induction _ (fun S : Matrix (Idx a b k) (Idx a b k) ℂ => S.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      (fun i _ => posSemidef_mul_conjTranspose_same' (X i))
  have hcs : ((Fintype.card ι : ℝ) • (∑ i : ι, X i * (X i)ᴴ) - choiPow N k).PosSemidef := by
    refine posSemidef_of_isHermitian_re_nonneg
      ((hsum_psd.smul (Nat.cast_nonneg _)).1.sub hN_psd.1) fun v => ?_
    have h1 : (star v ⬝ᵥ choiPow N k *ᵥ v).re =
        ∑ x : Idx a b k, ‖∑ i : ι, ((X i)ᴴ *ᵥ v) x‖ ^ 2 := by
      rw [hN_sq, ← Matrix.mulVec_mulVec]
      have hdot : star v ⬝ᵥ (∑ i, X i) *ᵥ ((∑ i, X i)ᴴ *ᵥ v) =
          star ((∑ i, X i)ᴴ *ᵥ v) ⬝ᵥ ((∑ i, X i)ᴴ *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← Matrix.conjTranspose_conjTranspose (∑ i, X i)]
        rw [Matrix.vecMul_conjTranspose, star_star]
      rw [hdot, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (star (((∑ i, X i)ᴴ *ᵥ v) x) * ((∑ i, X i)ᴴ *ᵥ v) x).re = _
      rw [← Complex.normSq_eq_norm_sq, mul_comm]
      change (((∑ i, X i)ᴴ *ᵥ v) x * starRingEnd ℂ (((∑ i, X i)ᴴ *ᵥ v) x)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
      congr 1
      simp only [Matrix.conjTranspose_sum, Matrix.sum_mulVec, Finset.sum_apply]
    have h2 : (star v ⬝ᵥ ((Fintype.card ι : ℝ) • ∑ i : ι, X i * (X i)ᴴ) *ᵥ v).re =
        (Fintype.card ι : ℝ) * ∑ x : Idx a b k, ∑ i : ι, ‖((X i)ᴴ *ᵥ v) x‖ ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
      congr 1
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mulVec_mulVec]
      have hdot : star v ⬝ᵥ X i *ᵥ ((X i)ᴴ *ᵥ v) = star ((X i)ᴴ *ᵥ v) ⬝ᵥ ((X i)ᴴ *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← Matrix.conjTranspose_conjTranspose (X i)]
        rw [Matrix.vecMul_conjTranspose, star_star]
      rw [hdot, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (star (((X i)ᴴ *ᵥ v) x) * ((X i)ᴴ *ᵥ v) x).re = _
      rw [← Complex.normSq_eq_norm_sq, mul_comm]
      change (((X i)ᴴ *ᵥ v) x * starRingEnd ℂ (((X i)ᴴ *ᵥ v) x)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc ‖∑ i : ι, ((X i)ᴴ *ᵥ v) x‖ ^ 2
      _ ≤ (∑ i : ι, ‖((X i)ᴴ *ᵥ v) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ : Finset ι).card * ∑ i : ι, ‖((X i)ᴴ *ᵥ v) x‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (Fintype.card ι : ℝ) * ∑ i : ι, ‖((X i)ᴴ *ᵥ v) x‖ ^ 2 := by simp
  have hsum_dom : (∑ i : ι, lam i • choiPow M k - ∑ i : ι, X i * (X i)ᴴ).PosSemidef := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_induction _ (fun S : Matrix (Idx a b k) (Idx a b k) ℂ => S.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun i _ => hdom i)
  have hsm_dom : ((Fintype.card ι : ℝ) • (∑ i : ι, lam i • choiPow M k) -
      (Fintype.card ι : ℝ) • (∑ i : ι, X i * (X i)ᴴ)).PosSemidef := by
    rw [← smul_sub]
    exact hsum_dom.smul (Nat.cast_nonneg _)
  have hdiff_eq : C • choiPow M k - choiPow N k =
      ((C - (Fintype.card ι : ℝ) * (∑ i : ι, lam i)) • choiPow M k) +
        (((Fintype.card ι : ℝ) • (∑ i : ι, lam i • choiPow M k) -
          (Fintype.card ι : ℝ) • (∑ i : ι, X i * (X i)ᴴ)) +
          ((Fintype.card ι : ℝ) • (∑ i : ι, X i * (X i)ᴴ) - choiPow N k)) := by
    rw [← Finset.sum_smul, smul_smul, sub_smul]
    abel
  rw [hdiff_eq]
  refine (hM_psd.smul ?_).add (hsm_dom.add hcs)
  dsimp [C]; nlinarith [hlam_sum_nn]

private lemma posSemidef_choiAB_dom_of_choiPow_dom {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a]
    {N M : MatrixMap a b ℂ} (hN : IsCPTP N) (hM : IsCPTP M)
    {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 ≤ C)
    (hdom : (C • choiPow M k - choiPow N k).PosSemidef) :
    (C • choiAB M - choiAB N).PosSemidef := by
  have hN_psd : (choiAB N).PosSemidef := choiAB_posSemidef_of_CP hN.1
  have hM_psd : (choiAB M).PosSemidef := choiAB_posSemidef_of_CP hM.1
  refine posSemidef_of_isHermitian_re_nonneg
    ((hM_psd.smul hC).1.sub hN_psd.1) fun v => ?_
  let a₀ : a := Classical.arbitrary a
  let t₀ : Fin k := ⟨0, hk⟩
  let Rest := {t : Fin k // t ≠ t₀}
  let w : (Rest → b) → Idx a b k → ℂ := fun y' ⟨x, y⟩ =>
    if h : ∀ t : Fin k, (ht : t ≠ t₀) → x t = a₀ ∧ y t = y' ⟨t, ht⟩ then v (x t₀, y t₀) else 0
  have hval : ∀ (E : MatrixMap a b ℂ) (hE_tp : E.IsTracePreserving),
      (∑ y' : Rest → b, star (w y') ⬝ᵥ choiPow E k *ᵥ w y') = star v ⬝ᵥ choiAB E *ᵥ v := by
    intro E hE_tp
    have hterm : ∀ y' : Rest → b, star (w y') ⬝ᵥ choiPow E k *ᵥ w y' =
        (star v ⬝ᵥ choiAB E *ᵥ v) *
          ∏ t : Rest, E (Matrix.single a₀ a₀ 1) (y' t) (y' t) := by
      intro y'
      let x₀ : Fin k → a := fun t => if t = t₀ then a₀ else a₀
      let eSub : (a × b) ≃ {p : Idx a b k // ∀ t (ht : t ≠ t₀), p.1 t = a₀ ∧ p.2 t = y' ⟨t, ht⟩} :=
        { toFun := fun q => ⟨(fun t => if t = t₀ then q.1 else a₀, fun t => if ht : t = t₀ then q.2 else y' ⟨t, ht⟩),
            fun t ht => by simp [ht]⟩
          invFun := fun p => (p.1.1 t₀, p.1.2 t₀)
          left_inv := fun ⟨q₁, q₂⟩ => by simp
          right_inv := fun ⟨⟨x, y⟩, h⟩ => by
            ext t
            · by_cases ht : t = t₀
              · subst ht; simp
              · simp [ht]; exact (h t ht).1.symm
            · by_cases ht : t = t₀
              · subst ht; simp
              · simp [ht]; exact (h t ht).2.symm }
      have hsub_sum : ∀ f : Idx a b k → ℂ,
          (∑ p : Idx a b k, (if h : ∀ t (ht : t ≠ t₀), p.1 t = a₀ ∧ p.2 t = y' ⟨t, ht⟩ then f p else 0)) =
            ∑ q : a × b, f (eSub q).1 := by
        intro f
        classical
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun p : Idx a b k => ∀ t (ht : t ≠ t₀), p.1 t = a₀ ∧ p.2 t = y' ⟨t, ht⟩)]
        have hzero : (∑ p : {p : Idx a b k // ¬ ∀ t (ht : t ≠ t₀), p.1 t = a₀ ∧ p.2 t = y' ⟨t, ht⟩},
            if h : ∀ t (ht : t ≠ t₀), p.1.1 t = a₀ ∧ p.1.2 t = y' ⟨t, ht⟩ then f p.1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => dif_neg p.2
        have hpos_s : (∑ p : {p : Idx a b k // ∀ t (ht : t ≠ t₀), p.1 t = a₀ ∧ p.2 t = y' ⟨t, ht⟩},
            if h : ∀ t (ht : t ≠ t₀), p.1.1 t = a₀ ∧ p.1.2 t = y' ⟨t, ht⟩ then f p.1 else 0) =
            ∑ p : {p : Idx a b k // ∀ t (ht : t ≠ t₀), p.1 t = a₀ ∧ p.2 t = y' ⟨t, ht⟩}, f p.1 :=
          Finset.sum_congr rfl fun p _ => dif_pos p.2
        rw [hpos_s, hzero, add_zero]
        exact (eSub.sum_comp (fun p => f p.1)).symm
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w]
      have hstep1 : (∑ i : Idx a b k,
          star (if h : ∀ t (ht : t ≠ t₀), i.1 t = a₀ ∧ i.2 t = y' ⟨t, ht⟩ then v (i.1 t₀, i.2 t₀) else 0) *
            ∑ j : Idx a b k, choiPow E k i j *
              (if h : ∀ t (ht : t ≠ t₀), j.1 t = a₀ ∧ j.2 t = y' ⟨t, ht⟩ then v (j.1 t₀, j.2 t₀) else 0)) =
          ∑ i : a × b, ∑ j : a × b,
            star (v i) * choiPow E k (eSub i).1 (eSub j).1 * v j := by
        have ha : (∑ i : Idx a b k,
            star (if h : ∀ t (ht : t ≠ t₀), i.1 t = a₀ ∧ i.2 t = y' ⟨t, ht⟩ then v (i.1 t₀, i.2 t₀) else 0) *
              ∑ j : Idx a b k, choiPow E k i j *
                (if h : ∀ t (ht : t ≠ t₀), j.1 t = a₀ ∧ j.2 t = y' ⟨t, ht⟩ then v (j.1 t₀, j.2 t₀) else 0)) =
            ∑ i : Idx a b k, if h : ∀ t (ht : t ≠ t₀), i.1 t = a₀ ∧ i.2 t = y' ⟨t, ht⟩ then
              star (v (i.1 t₀, i.2 t₀)) *
                ∑ j : Idx a b k, if h' : ∀ t (ht : t ≠ t₀), j.1 t = a₀ ∧ j.2 t = y' ⟨t, ht⟩ then
                  choiPow E k i j * v (j.1 t₀, j.2 t₀) else 0
              else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
          · simp
        rw [ha, hsub_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hb : (∑ j : Idx a b k, if h' : ∀ t (ht : t ≠ t₀), j.1 t = a₀ ∧ j.2 t = y' ⟨t, ht⟩ then
              choiPow E k (eSub i).1 j * v (j.1 t₀, j.2 t₀) else 0) =
            ∑ j : a × b, choiPow E k (eSub i).1 (eSub j).1 * v j := by
          rw [hsub_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [eSub]
        rw [hb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [eSub]; ring
      rw [hstep1]
      have hchoi : ∀ i j : a × b,
          choiPow E k (eSub i).1 (eSub j).1 =
            choiAB E i j * ∏ t : Rest, E (Matrix.single a₀ a₀ 1) (y' t) (y' t) := by
        intro i j
        simp only [choiPow, prodChoi, Matrix.of_apply, eSub, Equiv.coe_fn_mk]
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
          (fun t => choiAB E (if t = t₀ then i.1 else a₀, if ht : t = t₀ then i.2 else y' ⟨t, ht⟩)
            (if t = t₀ then j.1 else a₀, if ht : t = t₀ then j.2 else y' ⟨t, ht⟩))
          (Finset.mem_univ t₀)]
        refine congrArg₂ (· * ·) ?_ ?_
        · simp
        · let f₀ : Fin k → ℂ := fun x =>
            if hx : x = t₀ then 1 else E (Matrix.single a₀ a₀ 1) (y' ⟨x, hx⟩) (y' ⟨x, hx⟩)
          have hsub_eq : (∏ x ∈ Finset.univ.erase t₀,
              choiAB E (if x = t₀ then i.1 else a₀, if ht : x = t₀ then i.2 else y' ⟨x, ht⟩)
                (if x = t₀ then j.1 else a₀, if ht : x = t₀ then j.2 else y' ⟨x, ht⟩)) =
              ∏ x ∈ Finset.univ.erase t₀, f₀ x := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hx' : x ≠ t₀ := (Finset.mem_erase.mp hx).1
            simp only [f₀, if_neg hx', dif_neg hx', choiAB, choi, MatrixMap.choi_matrix, Matrix.of_apply]
          have hps : (∏ t : Rest, f₀ t.1) = ∏ x ∈ Finset.univ.erase t₀, f₀ x :=
            (Finset.prod_subtype (Finset.univ.erase t₀) (p := fun t => t ≠ t₀)
              (fun t => by simp) f₀).symm
          rw [hsub_eq, ← hps]
          refine Finset.prod_congr rfl fun t _ => ?_
          dsimp [f₀]; exact dif_neg t.2
      simp_rw [hchoi]
      have hfactor : (∑ i : a × b, ∑ j : a × b,
          star (v i) * (choiAB E i j * ∏ t : Rest, E (Matrix.single a₀ a₀ 1) (y' t) (y' t)) * v j) =
          (∑ i : a × b, star (v i) * ∑ j : a × b, choiAB E i j * v j) *
            ∏ t : Rest, E (Matrix.single a₀ a₀ 1) (y' t) (y' t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      exact hfactor
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hsum1 : (∑ y' : Rest → b, ∏ t : Rest, E (Matrix.single a₀ a₀ 1) (y' t) (y' t)) = 1 := by
      rw [← Fintype.prod_sum (fun (t : Rest) (z : b) => E (Matrix.single a₀ a₀ 1) z z)]
      refine Finset.prod_eq_one fun t _ => ?_
      change (E (Matrix.single a₀ a₀ 1)).trace = 1
      rw [hE_tp]
      simp [Matrix.trace, Matrix.diag, Matrix.single]
    rw [hsum1, mul_one]
  have hnonneg : ∀ y' : Rest → b, 0 ≤ (star (w y') ⬝ᵥ (C • choiPow M k - choiPow N k) *ᵥ w y').re := by
    intro y'
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 (w y'))).1
  have hsum_nn := Finset.sum_nonneg fun y' (_ : y' ∈ Finset.univ) => hnonneg y'
  have hsum_eq : (∑ y' : Rest → b, (star (w y') ⬝ᵥ (C • choiPow M k - choiPow N k) *ᵥ w y').re) =
      (star v ⬝ᵥ (C • choiAB M - choiAB N) *ᵥ v).re := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← Complex.re_sum, ← Complex.re_sum, hval M hM.2, hval N hN.2]
  linarith

private lemma trace_idTensor_tensorPow_pureState {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {N : MatrixMap a b ℂ} (hN_tp : N.IsTracePreserving)
    (m r : ℕ) {ψ : Fin (r + 1) × (Fin m → a) → ℂ} (hψ : IsUnitVec ψ) :
    (idTensor (Fin (r + 1)) (tensorPow N m) (pureState ψ)).trace = 1 := by
  let Mψ : Matrix (Fin (r + 1) × (Fin m → b)) (Idx a b m) ℂ :=
    Matrix.of fun (u, y) (x, y') => if y = y' then ψ (u, x) else 0
  have hid := idTensor_pureState_eq (tensorPow N m) ψ
  dsimp at hid
  rw [hid, choiAB_tensorPow_eq]
  change (Mψ * choiPow N m * Mψᴴ).trace = 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Mψ, Matrix.of_apply]
  have hsum_y : ∀ x₁ x₂ : Fin m → a, (∑ y : Fin m → b, choiPow N m (x₁, y) (x₂, y)) =
      if x₁ = x₂ then 1 else 0 := by
    intro x₁ x₂
    simp only [choiPow, prodChoi, Matrix.of_apply, choiAB, choi, MatrixMap.choi_matrix]
    rw [← Fintype.prod_sum (fun i yi => N (Matrix.single (x₁ i) (x₂ i) 1) yi yi)]
    have htr_i : ∀ i : Fin m, (∑ yi : b, N (Matrix.single (x₁ i) (x₂ i) 1) yi yi) =
        if x₁ i = x₂ i then 1 else 0 := by
      intro i
      change (N (Matrix.single (x₁ i) (x₂ i) 1)).trace = _
      rw [hN_tp]
      simp only [Matrix.trace, Matrix.diag, Matrix.single, Matrix.of_apply, Finset.sum_boole]
      by_cases h : x₁ i = x₂ i
      · rw [if_pos h, h]
        have heq : Finset.univ.filter (fun x : a => x₂ i = x ∧ x₂ i = x) = {x₂ i} := by
          ext x; simp [eq_comm]
        rw [heq, Finset.card_singleton]; simp
      · rw [if_neg h]
        have heq : Finset.univ.filter (fun x : a => x₁ i = x ∧ x₂ i = x) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro h1 h2; exact h (h1.trans h2.symm)
        rw [heq, Finset.card_empty]; simp
    simp_rw [htr_i]
    by_cases h : x₁ = x₂
    · subst h; simp
    · rw [if_neg h]
      have hne : ∃ i, x₁ i ≠ x₂ i := by by_contra hall; push Not at hall; exact h (funext hall)
      rcases hne with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hpt : ∀ p : Fin (r + 1) × (Fin m → b),
      (∑ x : Idx a b m, (∑ x_1 : Idx a b m,
        (if p.2 = x_1.2 then ψ (p.1, x_1.1) else 0) * choiPow N m x_1 x) *
          star (if p.2 = x.2 then ψ (p.1, x.1) else 0)) =
      ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a,
        ψ (p.1, x₁) * choiPow N m (x₁, p.2) (x₂, p.2) * star (ψ (p.1, x₂)) := by
    intro ⟨u, y⟩
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      have hpt2 : ∀ x₂ : Fin m → a,
          (∑ x_1 : Idx a b m, (if y = x_1.2 then ψ (u, x_1.1) else 0) * choiPow N m x_1 (x₂, y)) =
          ∑ x₁ : Fin m → a, ψ (u, x₁) * choiPow N m (x₁, y) (x₂, y) := by
        intro x₂
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy'.symm]
        · intro h; exact absurd (Finset.mem_univ y) h
      simp_rw [hpt2, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro y' _ hy'; simp [hy'.symm]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hs : (∑ p : Fin (r + 1) × (Fin m → b), ∑ x : Idx a b m,
      (∑ x_1 : Idx a b m, (if p.2 = x_1.2 then ψ (p.1, x_1.1) else 0) * choiPow N m x_1 x) *
        star (if p.2 = x.2 then ψ (p.1, x.1) else 0)) =
      ∑ p : Fin (r + 1) × (Fin m → b), ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a,
        ψ (p.1, x₁) * choiPow N m (x₁, p.2) (x₂, p.2) * star (ψ (p.1, x₂)) :=
    Finset.sum_congr rfl fun p _ => hpt p
  rw [hs, Fintype.sum_prod_type]
  calc ∑ u : Fin (r + 1), ∑ y : Fin m → b, ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a,
        ψ (u, x₁) * choiPow N m (x₁, y) (x₂, y) * star (ψ (u, x₂))
    _ = ∑ u : Fin (r + 1), ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a,
          (ψ (u, x₁) * star (ψ (u, x₂))) * ∑ y : Fin m → b, choiPow N m (x₁, y) (x₂, y) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ u : Fin (r + 1), ∑ x₁ : Fin m → a, ψ (u, x₁) * star (ψ (u, x₁)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x₁ _ => ?_
        simp_rw [hsum_y]
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x₂ _ hx₂; simp [Ne.symm hx₂]
        · intro h; exact absurd (Finset.mem_univ x₁) h
    _ = star ψ ⬝ᵥ ψ := by
        rw [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x₁ _ => by
          rw [Pi.star_apply, mul_comm]
    _ = 1 := hψ

private lemma nonempty_output_of_tp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] {N : MatrixMap a b ℂ} (hN_tp : N.IsTracePreserving) :
    Nonempty b := by
  by_contra hb
  rw [not_nonempty_iff] at hb
  have htr : (N (Matrix.single (Classical.arbitrary a) (Classical.arbitrary a) 1)).trace = 1 := by
    rw [hN_tp]
    simp [Matrix.trace, Matrix.diag, Matrix.single]
  have hz : (N (Matrix.single (Classical.arbitrary a) (Classical.arbitrary a) 1)).trace = 0 := by
    simp [Matrix.trace]
  rw [hz] at htr
  exact zero_ne_one htr

private lemma suppLE_of_posSemidef_dom {d : Type} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (_hσ : σ.PosSemidef)
    {C : ℝ} (hdom : (C • σ - ρ).PosSemidef) : SuppLE ρ σ := by
  intro v hv
  have hdom_re : 0 ≤ (star v ⬝ᵥ (C • σ - ρ) *ᵥ v).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 v)).1
  have hρ_re : 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 v)).1
  have hσ_z : star v ⬝ᵥ σ *ᵥ v = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hσ_z,
    smul_zero, zero_sub, Complex.neg_re] at hdom_re
  have hre0 : (star v ⬝ᵥ ρ *ᵥ v).re = 0 := le_antisymm (by linarith) hρ_re
  have hsq : ρ = msqrt ρ * (msqrt ρ)ᴴ := by
    have hms := mpow_posSemidef hρ (1 / 2)
    rw [← msqrt_eq_mpow_half hρ] at hms
    rw [hms.1.eq, msqrt_eq_mpow_half hρ, ← mpow_add_nz hρ (by norm_num) (by norm_num) (by norm_num)]
    norm_num; exact (mpow_one_eq hρ).symm
  have hnorm_sum : (star v ⬝ᵥ ρ *ᵥ v).re = ∑ i : d, ‖((msqrt ρ)ᴴ *ᵥ v) i‖ ^ 2 := by
    conv_lhs => rw [hsq, ← Matrix.mulVec_mulVec]
    have hdot : star v ⬝ᵥ msqrt ρ *ᵥ ((msqrt ρ)ᴴ *ᵥ v) =
        star ((msqrt ρ)ᴴ *ᵥ v) ⬝ᵥ ((msqrt ρ)ᴴ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [← Matrix.conjTranspose_conjTranspose (msqrt ρ)]
      rw [Matrix.vecMul_conjTranspose, star_star]
    rw [hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (star (((msqrt ρ)ᴴ *ᵥ v) i) * ((msqrt ρ)ᴴ *ᵥ v) i).re = _
    rw [← Complex.normSq_eq_norm_sq, mul_comm]
    change (((msqrt ρ)ᴴ *ᵥ v) i * starRingEnd ℂ (((msqrt ρ)ᴴ *ᵥ v) i)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [hnorm_sum] at hre0
  have hvec0 : (msqrt ρ)ᴴ *ᵥ v = 0 := by
    ext i
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖((msqrt ρ)ᴴ *ᵥ v) j‖) |>.mp
      hre0 i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  rw [hsq, ← Matrix.mulVec_mulVec, hvec0, Matrix.mulVec_zero]

private lemma trace_mul_conjTranspose_eq_zero {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂]
    (Z : Matrix d₁ d₂ ℂ) (hz : (Z * Zᴴ).trace.re = 0) : Z = 0 := by
  have hsum : (Z * Zᴴ).trace.re = ∑ i : d₁, ∑ j : d₂, ‖Z i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    change (Z i j * starRingEnd ℂ (Z i j)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [hsum] at hz
  ext i j
  have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg ‖Z r c‖)
    |>.mp hz i (Finset.mem_univ i)
  have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg ‖Z i c‖)
    |>.mp h1 j (Finset.mem_univ j)
  rw [sq_eq_zero_iff, norm_eq_zero] at h2
  exact h2

private lemma sandwichedTrace_pos_of_suppLE {d : Type} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ_tr : ρ.trace = 1) (hsupp : SuppLE ρ σ) {p : ℝ} (hp : 1 < p) :
    0 < sandwichedTrace p ρ σ := by
  let s : ℝ := (1 - p) / (2 * p)
  let A : Matrix d d ℂ := mpow σ s * ρ * mpow σ s
  have hσs_psd : (mpow σ s).PosSemidef := mpow_posSemidef hσ s
  have hA_psd : A.PosSemidef := by
    have h := hρ.mul_mul_conjTranspose_same (mpow σ s)
    rwa [hσs_psd.1.eq] at h
  have hAp_psd : (mpow A p).PosSemidef := mpow_posSemidef hA_psd p
  have hQ_nn : 0 ≤ sandwichedTrace p ρ σ := by
    change 0 ≤ (mpow A p).trace.re
    have h := hAp_psd.trace_nonneg
    exact (Complex.le_def.mp h).1
  refine lt_of_le_of_ne hQ_nn ?_
  intro hQ0
  have hQ0' : (mpow A p).trace.re = 0 := hQ0.symm
  let UA := hA_psd.1.eigenvectorUnitary
  let evA := hA_psd.1.eigenvalues
  have htrA : (mpow A p).trace.re = ∑ i : d, evA i ^ p := by
    have hmp : mpow A p = (UA : Matrix d d ℂ) * diagonal (fun i => ((evA i ^ p : ℝ) : ℂ)) *
        (UA : Matrix d d ℂ)ᴴ := by
      dsimp [UA, evA]
      conv_lhs => rw [posSemidef_spectral hA_psd, mpow_eq_conj]
    rw [hmp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [htrA] at hQ0'
  have hev0 : ∀ i : d, evA i = 0 := fun i => by
    have hpow := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hA_psd.eigenvalues_nonneg j) p)
      |>.mp hQ0' i (Finset.mem_univ i)
    exact (Real.rpow_eq_zero (hA_psd.eigenvalues_nonneg i) (by linarith : p ≠ 0)).mp hpow
  have hA0 : A = 0 := by
    conv_lhs => rw [posSemidef_spectral hA_psd]
    have hd0 : diagonal (fun i => ((evA i : ℝ) : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hev0]
    change (UA : Matrix d d ℂ) * diagonal (fun i => ((evA i : ℝ) : ℂ)) * (UA : Matrix d d ℂ)ᴴ = 0
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  have hsq : ρ = msqrt ρ * (msqrt ρ)ᴴ := by
    have hms := mpow_posSemidef hρ (1 / 2)
    rw [← msqrt_eq_mpow_half hρ] at hms
    rw [hms.1.eq, msqrt_eq_mpow_half hρ, ← mpow_add_nz hρ (by norm_num) (by norm_num) (by norm_num)]
    norm_num; exact (mpow_one_eq hρ).symm
  have hZ0 : mpow σ s * msqrt ρ = 0 := by
    refine trace_mul_conjTranspose_eq_zero _ ?_
    rw [Matrix.conjTranspose_mul, hσs_psd.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (msqrt ρ),
      ← hsq, ← Matrix.mul_assoc]
    change A.trace.re = 0
    rw [hA0, Matrix.trace_zero, Complex.zero_re]
  let Uσ := hσ.1.eigenvectorUnitary
  let evσ := hσ.1.eigenvalues
  let Pσ : Matrix d d ℂ := (Uσ : Matrix d d ℂ) *
      diagonal (fun i => if evσ i = 0 then (0 : ℂ) else 1) * (Uσ : Matrix d d ℂ)ᴴ
  have hPσ_eq : mpow σ (-s) * mpow σ s = Pσ := by
    dsimp [Pσ, Uσ, evσ]
    conv_lhs => rw [posSemidef_spectral hσ, mpow_eq_conj, mpow_eq_conj, conj_unitary_mul]
    congr 2; congr 1; ext i
    by_cases h0 : hσ.1.eigenvalues i = 0
    · have hs_nz : s ≠ 0 := by dsimp [s]; exact div_ne_zero (by linarith) (by linarith)
      simp [h0, Real.zero_rpow hs_nz, Real.zero_rpow (neg_ne_zero.mpr hs_nz)]
    · have hpos : 0 < hσ.1.eigenvalues i := lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm h0)
      rw [if_neg h0, ← Complex.ofReal_mul, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
  have hPρ0 : Pσ * ρ = 0 := by
    calc Pσ * ρ
      _ = (mpow σ (-s) * mpow σ s) * (msqrt ρ * (msqrt ρ)ᴴ) := by rw [hPσ_eq, ← hsq]
      _ = mpow σ (-s) * (mpow σ s * msqrt ρ) * (msqrt ρ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZ0, Matrix.mul_zero, Matrix.zero_mul]
  have h1mP_eq : 1 - Pσ = (Uσ : Matrix d d ℂ) *
      diagonal (fun i => if evσ i = 0 then (1 : ℂ) else 0) * (Uσ : Matrix d d ℂ)ᴴ := by
    have h1U : (1 : Matrix d d ℂ) = (Uσ : Matrix d d ℂ) * (1 : Matrix d d ℂ) * (Uσ : Matrix d d ℂ)ᴴ := by
      rw [Matrix.mul_one, unitary_mul_conjTranspose]
    conv_lhs => lhs; rw [h1U]
    dsimp [Pσ]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]; split_ifs <;> ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hσ1mP : σ * (1 - Pσ) = 0 := by
    rw [h1mP_eq]
    conv_lhs => lhs; rw [posSemidef_spectral hσ]
    rw [conj_unitary_mul]
    have hd0 : diagonal (fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ) *
        (if evσ i = 0 then (1 : ℂ) else 0)) = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; dsimp [evσ]; by_cases h0 : hσ.1.eigenvalues i = 0 <;> simp [h0]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  have hρ1mP : ρ * (1 - Pσ) = 0 := by
    ext i j
    have hv := hsupp ((1 - Pσ) *ᵥ Pi.single j 1) (by rw [Matrix.mulVec_mulVec, hσ1mP, Matrix.zero_mulVec])
    have hcol : (ρ * (1 - Pσ)) i j = (ρ *ᵥ ((1 - Pσ) *ᵥ Pi.single j 1)) i := by
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, hv]; rfl
  have hPσ_herm : Pσ.IsHermitian := by
    have hPσ_eq' : Pσ = (Uσ : Matrix d d ℂ) *
        diagonal (fun i => ((if evσ i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) * (Uσ : Matrix d d ℂ)ᴴ := by
      dsimp [Pσ]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hPσ_eq']
    exact conj_unitary_isHermitian Uσ _
  have h1mP_herm : (1 - Pσ).IsHermitian := Matrix.isHermitian_one.sub hPσ_herm
  have h1mPρ : (1 - Pσ) * ρ = 0 := by
    have h := congrArg Matrix.conjTranspose hρ1mP
    rwa [Matrix.conjTranspose_mul, h1mP_herm.eq, hρ.1.eq, Matrix.conjTranspose_zero] at h
  have hρ0 : ρ = 0 := by
    calc ρ = (Pσ + (1 - Pσ)) * ρ := by rw [add_sub_cancel, Matrix.one_mul]
      _ = Pσ * ρ + (1 - Pσ) * ρ := Matrix.add_mul _ _ _
      _ = 0 := by rw [hPρ0, h1mPρ, add_zero]
  rw [hρ0, Matrix.trace_zero] at hρ_tr
  exact zero_ne_one hρ_tr

private lemma trace_im_eq_zero_of_isHermitian {d : Type} [Fintype d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) : H.trace.im = 0 := by
  have hc : starRingEnd ℂ H.trace = H.trace := by
    simp only [Matrix.trace, Matrix.diag, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hH.apply i i
  exact Complex.conj_eq_iff_im.mp hc

private lemma reindex_conjTranspose' {d₁ d₂ : Type} (e : d₁ ≃ d₂) (M : Matrix d₁ d₁ ℂ) :
    (Matrix.reindex e e M)ᴴ = Matrix.reindex e e Mᴴ := by
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma kronFun_smul_fun {m : ℕ} {β : Type} (c : Fin m → ℝ)
    (A : Fin m → Matrix β β ℂ) :
    kronFun (fun s => c s • A s) = (∏ s : Fin m, c s) • kronFun A := by
  ext x y
  simp only [kronFun, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul,
    Complex.ofReal_prod, Finset.prod_mul_distrib]

private lemma trace_reindex {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂]
    (e : d₁ ≃ d₂) (M : Matrix d₁ d₁ ℂ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => M i i)

private lemma sandwichedTrace_reindex {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂)
    {ρ σ : Matrix d₁ d₁ ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (p : ℝ) :
    sandwichedTrace p (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = sandwichedTrace p ρ σ := by
  unfold sandwichedTrace
  rw [reindex_mpow e hσ, ← reindex_mul', ← reindex_mul']
  have hinner : (mpow σ ((1 - p) / (2 * p)) * ρ * mpow σ ((1 - p) / (2 * p))).PosSemidef := by
    have h := hρ.mul_mul_conjTranspose_same (mpow σ ((1 - p) / (2 * p)))
    rwa [(mpow_posSemidef hσ ((1 - p) / (2 * p))).1.eq] at h
  rw [reindex_mpow e hinner, trace_reindex]

private lemma kronFun_sandwichedTrace {k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (p : ℝ) :
    sandwichedTrace p (kronFun (fun _ : Fin k => ρ)) (kronFun (fun _ : Fin k => σ)) =
      sandwichedTrace p ρ σ ^ k := by
  unfold sandwichedTrace
  rw [kronFun_mpow (fun _ : Fin k => hσ) ((1 - p) / (2 * p)), kronFun_mul, kronFun_mul]
  let A := mpow σ ((1 - p) / (2 * p)) * ρ * mpow σ ((1 - p) / (2 * p))
  have hA : A.PosSemidef := by
    have h := hρ.mul_mul_conjTranspose_same (mpow σ ((1 - p) / (2 * p)))
    rwa [(mpow_posSemidef hσ ((1 - p) / (2 * p))).1.eq] at h
  rw [kronFun_mpow (fun _ : Fin k => hA) p]
  have htr : (kronFun (fun _ : Fin k => mpow A p)).trace = (mpow A p).trace ^ k := by
    simp only [Matrix.trace, Matrix.diag, kronFun, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin k) z => mpow A p z z)]
    simp
  have hre_eq : (mpow A p).trace = (((mpow A p).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (trace_im_eq_zero_of_isHermitian (mpow_posSemidef hA p).1)
  rw [htr]
  conv_lhs => rw [hre_eq, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma idTensor_kron_pureState {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (E : MatrixMap a b ℂ) (m k r : ℕ)
    (ψ : Fin (r + 1) × (Fin m → a) → ℂ) (hψ : IsUnitVec ψ) :
    let r' := (r + 1) ^ k - 1
    let eR : (Fin k → Fin (r + 1)) ≃ Fin (r' + 1) :=
      Fintype.equivFinOfCardEq (by
        simp [r', Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos r))])
    let eM : (Fin k × Fin m) ≃ Fin (m * k) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm k m))
    let ψk : Fin (r' + 1) × (Fin (m * k) → a) → ℂ := fun (u', x) =>
      ∏ t : Fin k, ψ (eR.symm u' t, fun j => x (eM (t, j)))
    let eOut : (Fin k → Fin (r + 1) × (Fin m → b)) ≃ Fin (r' + 1) × (Fin (m * k) → b) :=
      { toFun := fun f => (eR (fun t => (f t).1), fun z => (f (eM.symm z).1).2 (eM.symm z).2)
        invFun := fun (u', y') t => (eR.symm u' t, fun j => y' (eM (t, j)))
        left_inv := fun f => by ext t; simp; simp
        right_inv := fun ⟨u', y'⟩ => by ext; simp; simp }
    IsUnitVec ψk ∧
    idTensor (Fin (r' + 1)) (tensorPow E (m * k)) (pureState ψk) =
      Matrix.reindex eOut eOut (kronFun (fun _ : Fin k => idTensor (Fin (r + 1)) (tensorPow E m) (pureState ψ))) := by
  intro r' eR eM ψk eOut
  let eA : (Fin k → Fin m → a) ≃ (Fin (m * k) → a) :=
    { toFun := fun g z => g (eM.symm z).1 (eM.symm z).2
      invFun := fun x t j => x (eM (t, j))
      left_inv := fun g => by ext t j; simp
      right_inv := fun x => by ext z; simp }
  refine ⟨?_, ?_⟩
  · rw [IsUnitVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Pi.star_apply]
    rw [← eR.sum_comp (fun u => ∑ x : Fin (m * k) → a,
      star (ψk (u, x)) * ψk (u, x))]
    have heA_sum : ∀ u : Fin k → Fin (r + 1),
        (∑ x : Fin (m * k) → a, star (ψk (eR u, x)) * ψk (eR u, x)) =
        ∑ g : Fin k → Fin m → a, ∏ t : Fin k, star (ψ (u t, g t)) * ψ (u t, g t) := by
      intro u
      rw [← eA.sum_comp]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [ψk]
      simp only [eR.symm_apply_apply, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [eA]
    simp_rw [heA_sum]
    have hswap : (∑ u : Fin k → Fin (r + 1), ∑ g : Fin k → Fin m → a,
        ∏ t : Fin k, star (ψ (u t, g t)) * ψ (u t, g t)) =
        ∑ f : Fin k → Fin (r + 1) × (Fin m → a),
          ∏ t : Fin k, star (ψ (f t)) * ψ (f t) := by
      let eUG : (Fin k → Fin (r + 1)) × (Fin k → Fin m → a) ≃ (Fin k → Fin (r + 1) × (Fin m → a)) :=
        { toFun := fun (u, g) t => (u t, g t)
          invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
          left_inv := fun ⟨u, g⟩ => rfl
          right_inv := fun f => rfl }
      rw [← Fintype.sum_prod_type (f := fun p : (Fin k → Fin (r + 1)) × (Fin k → Fin m → a) =>
        ∏ t : Fin k, star (ψ (p.1 t, p.2 t)) * ψ (p.1 t, p.2 t))]
      exact eUG.sum_comp (fun f => ∏ t : Fin k, star (ψ (f t)) * ψ (f t))
    rw [hswap, ← Fintype.prod_sum (fun (_ : Fin k) p => star (ψ p) * ψ p)]
    refine Finset.prod_eq_one fun t _ => ?_
    simpa [IsUnitVec, dotProduct] using hψ
  · have hL := idTensor_pureState_eq (tensorPow E (m * k)) ψk
    have hR := idTensor_pureState_eq (tensorPow E m) ψ
    dsimp at hL hR
    rw [hL, hR, choiAB_tensorPow_eq, choiAB_tensorPow_eq]
    ext ⟨u₁', y₁'⟩ ⟨u₂', y₂'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, kronFun]
    have hcollapse : ∀ (u' : Fin (r' + 1)) (y' : Fin (m * k) → b)
        (x : Fin (m * k) → a),
        (∑ p : Idx a b (m * k), (if y' = p.2 then ψk (u', p.1) else 0) *
          choiPow E (m * k) p (x, y₂')) =
        ∑ x₁ : Fin (m * k) → a, ψk (u', x₁) * choiPow E (m * k) (x₁, y') (x, y₂') := by
      intro u' y' x
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y']
      · simp
      · intro y0 _ hy0; refine Finset.sum_eq_zero fun _ _ => by simp [hy0.symm]
      · intro h; exact absurd (Finset.mem_univ y') h
    have hLHS_simp : (∑ x : Idx a b (m * k),
        (∑ x_1 : Idx a b (m * k),
          (if y₁' = x_1.2 then ψk (u₁', x_1.1) else 0) * choiPow E (m * k) x_1 x) *
          star (if y₂' = x.2 then ψk (u₂', x.1) else 0)) =
        ∑ x₁ : Fin (m * k) → a, ∑ x₂ : Fin (m * k) → a,
          ψk (u₁', x₁) * choiPow E (m * k) (x₁, y₁') (x₂, y₂') * star (ψk (u₂', x₂)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y₂']
      · simp only [↓reduceIte]
        have hcol' : ∀ x₂ : Fin (m * k) → a,
            (∑ x_1 : Idx a b (m * k), (if y₁' = x_1.2 then ψk (u₁', x_1.1) else 0) *
              choiPow E (m * k) x_1 (x₂, y₂')) =
            ∑ x₁ : Fin (m * k) → a, ψk (u₁', x₁) * choiPow E (m * k) (x₁, y₁') (x₂, y₂') :=
          fun x₂ => hcollapse u₁' y₁' x₂
        simp_rw [hcol', Finset.sum_mul]
        rw [Finset.sum_comm]
      · intro y0 _ hy0; refine Finset.sum_eq_zero fun _ _ => by simp [hy0.symm]
      · intro h; exact absurd (Finset.mem_univ y₂') h
    rw [hLHS_simp]
    have hRHS_simp : ∀ t : Fin k,
        (∑ x : Idx a b m,
          (∑ x_1 : Idx a b m,
            (if (eOut.symm (u₁', y₁') t).2 = x_1.2 then ψ ((eOut.symm (u₁', y₁') t).1, x_1.1) else 0) *
              choiPow E m x_1 x) *
            star (if (eOut.symm (u₂', y₂') t).2 = x.2 then ψ ((eOut.symm (u₂', y₂') t).1, x.1) else 0)) =
        ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a,
          ψ (eR.symm u₁' t, x₁) *
            choiPow E m (x₁, fun j => y₁' (eM (t, j))) (x₂, fun j => y₂' (eM (t, j))) *
            star (ψ (eR.symm u₂' t, x₂)) := by
      intro t
      let u1 := (eOut.symm (u₁', y₁') t).1
      let y1 := (eOut.symm (u₁', y₁') t).2
      let u2 := (eOut.symm (u₂', y₂') t).1
      let y2 := (eOut.symm (u₂', y₂') t).2
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y2]
      · simp only [show (eOut.symm (u₂', y₂') t).2 = y2 from rfl, ↓reduceIte]
        have hcol' : ∀ x₂ : Fin m → a,
            (∑ x_1 : Idx a b m, (if y1 = x_1.2 then ψ (u1, x_1.1) else 0) * choiPow E m x_1 (x₂, y2)) =
            ∑ x₁ : Fin m → a, ψ (u1, x₁) * choiPow E m (x₁, y1) (x₂, y2) := by
          intro x₂
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y1]
          · simp only [↓reduceIte]
          · intro y0 _ hy0; simp [hy0.symm]
          · intro h; exact absurd (Finset.mem_univ y1) h
        have hstep1 : (∑ x₂ : Fin m → a,
            (∑ x_1 : Idx a b m, (if y1 = x_1.2 then ψ (u1, x_1.1) else 0) * choiPow E m x_1 (x₂, y2)) *
              star (ψ (u2, x₂))) =
            ∑ x₂ : Fin m → a, (∑ x₁ : Fin m → a, ψ (u1, x₁) * choiPow E m (x₁, y1) (x₂, y2)) *
              star (ψ (u2, x₂)) :=
          Finset.sum_congr rfl fun x₂ _ => congrArg (· * star (ψ (u2, x₂))) (hcol' x₂)
        change (∑ x₂ : Fin m → a,
            (∑ x_1 : Idx a b m, (if y1 = x_1.2 then ψ (u1, x_1.1) else 0) * choiPow E m x_1 (x₂, y2)) *
              star (ψ (u2, x₂))) = _
        rw [hstep1]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        rfl
      · intro y0 _ hy0; refine Finset.sum_eq_zero fun _ _ => by rw [if_neg hy0.symm, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y2) h
    simp_rw [hRHS_simp]
    rw [← eA.sum_comp]
    have hstep2 : ∀ g₁ : Fin k → Fin m → a,
        (∑ x₂ : Fin (m * k) → a,
          ψk (u₁', eA g₁) * choiPow E (m * k) (eA g₁, y₁') (x₂, y₂') * star (ψk (u₂', x₂))) =
        ∑ g₂ : Fin k → Fin m → a, ∏ t : Fin k,
          ψ (eR.symm u₁' t, g₁ t) *
            choiPow E m (g₁ t, fun j => y₁' (eM (t, j))) (g₂ t, fun j => y₂' (eM (t, j))) *
            star (ψ (eR.symm u₂' t, g₂ t)) := by
      intro g₁
      rw [← eA.sum_comp]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      have hchoi_mk : choiPow E (m * k) (eA g₁, y₁') (eA g₂, y₂') =
          ∏ t : Fin k, choiPow E m (g₁ t, fun j => y₁' (eM (t, j))) (g₂ t, fun j => y₂' (eM (t, j))) := by
        simp only [choiPow, prodChoi, Matrix.of_apply]
        rw [← eM.prod_comp, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => ?_
        simp [eA]
      rw [hchoi_mk]
      simp only [ψk, eA, Equiv.coe_fn_mk, eM.symm_apply_apply, star_prod,
        ← Finset.prod_mul_distrib]
    simp_rw [hstep2]
    have hswap : (∑ g₁ : Fin k → Fin m → a, ∑ g₂ : Fin k → Fin m → a, ∏ t : Fin k,
        ψ (eR.symm u₁' t, g₁ t) *
          choiPow E m (g₁ t, fun j => y₁' (eM (t, j))) (g₂ t, fun j => y₂' (eM (t, j))) *
          star (ψ (eR.symm u₂' t, g₂ t))) =
        ∏ t : Fin k, ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a,
          ψ (eR.symm u₁' t, x₁) *
            choiPow E m (x₁, fun j => y₁' (eM (t, j))) (x₂, fun j => y₂' (eM (t, j))) *
            star (ψ (eR.symm u₂' t, x₂)) := by
      let eGG : (Fin k → Fin m → a) × (Fin k → Fin m → a) ≃ (Fin k → (Fin m → a) × (Fin m → a)) :=
        { toFun := fun (g₁, g₂) t => (g₁ t, g₂ t)
          invFun := fun g => (fun t => (g t).1, fun t => (g t).2)
          left_inv := fun ⟨g₁, g₂⟩ => rfl
          right_inv := fun g => rfl }
      let F : Fin k → (Fin m → a) × (Fin m → a) → ℂ := fun t p =>
        ψ (eR.symm u₁' t, p.1) *
          choiPow E m (p.1, fun j => y₁' (eM (t, j))) (p.2, fun j => y₂' (eM (t, j))) *
          star (ψ (eR.symm u₂' t, p.2))
      have hprod_sum : (∑ i : Fin k → (Fin m → a) × (Fin m → a), ∏ t : Fin k, F t (i t)) =
          ∏ t : Fin k, ∑ p : (Fin m → a) × (Fin m → a), F t p :=
        (Fintype.prod_sum F).symm
      calc ∑ g₁ : Fin k → Fin m → a, ∑ g₂ : Fin k → Fin m → a, ∏ t : Fin k,
              ψ (eR.symm u₁' t, g₁ t) *
                choiPow E m (g₁ t, fun j => y₁' (eM (t, j))) (g₂ t, fun j => y₂' (eM (t, j))) *
                star (ψ (eR.symm u₂' t, g₂ t))
        _ = ∑ x : (Fin k → Fin m → a) × (Fin k → Fin m → a), ∏ t : Fin k,
              ψ (eR.symm u₁' t, x.1 t) *
                choiPow E m (x.1 t, fun j => y₁' (eM (t, j))) (x.2 t, fun j => y₂' (eM (t, j))) *
                star (ψ (eR.symm u₂' t, x.2 t)) :=
            (Fintype.sum_prod_type (f := fun x : (Fin k → Fin m → a) × (Fin k → Fin m → a) =>
              ∏ t : Fin k, ψ (eR.symm u₁' t, x.1 t) *
                choiPow E m (x.1 t, fun j => y₁' (eM (t, j))) (x.2 t, fun j => y₂' (eM (t, j))) *
                star (ψ (eR.symm u₂' t, x.2 t)))).symm
        _ = ∑ i : Fin k → (Fin m → a) × (Fin m → a), ∏ t : Fin k, F t (i t) :=
            (eGG.symm.sum_comp (fun x => ∏ t : Fin k,
              ψ (eR.symm u₁' t, x.1 t) *
                choiPow E m (x.1 t, fun j => y₁' (eM (t, j))) (x.2 t, fun j => y₂' (eM (t, j))) *
                star (ψ (eR.symm u₂' t, x.2 t)))).symm
        _ = ∏ t : Fin k, ∑ p : (Fin m → a) × (Fin m → a), F t p := hprod_sum
        _ = ∏ t : Fin k, ∑ x₁ : Fin m → a, ∑ x₂ : Fin m → a, F t (x₁, x₂) :=
            Finset.prod_congr rfl fun t _ => Fintype.sum_prod_type (F t)
    exact hswap

private lemma posSemidef_ptraceB {α β : Type} [Fintype α] [Fintype β]
    {H : Matrix (α × β) (α × β) ℂ} (hH : H.PosSemidef) : (ptraceB H).PosSemidef := by
  classical
  have hHerm : (ptraceB H).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, ptraceB, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hH.1.apply (i, k) (j, k)
  refine posSemidef_of_isHermitian_re_nonneg hHerm fun v => ?_
  let w : β → α × β → ℂ := fun y (x, y') => if y' = y then v x else 0
  have hsum : (star v ⬝ᵥ ptraceB H *ᵥ v) = ∑ y : β, star (w y) ⬝ᵥ H *ᵥ w y := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ptraceB, Matrix.of_apply, w]
    have hl : (∑ i : α, star (v i) * ∑ j : α, (∑ y : β, H (i, y) (j, y)) * v j) =
        ∑ y : β, ∑ i : α, ∑ j : α, star (v i) * H (i, y) (j, y) * v j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ i : α, ∑ j : α, ∑ y : β, star (v i) * (H (i, y) (j, y) * v j))
        _ = ∑ i : α, ∑ y : β, ∑ j : α, star (v i) * (H (i, y) (j, y) * v j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ y : β, ∑ i : α, ∑ j : α, star (v i) * H (i, y) (j, y) * v j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
    have hr : (∑ y : β, ∑ p : α × β, star (if p.2 = y then v p.1 else 0) *
        ∑ q : α × β, H p q * (if q.2 = y then v q.1 else 0)) =
        ∑ y : β, ∑ i : α, ∑ j : α, star (v i) * H (i, y) (j, y) * v j := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        have hin : ∀ i : α, (∑ q : α × β, H (i, y) q * (if q.2 = y then v q.1 else 0)) =
            ∑ j : α, H (i, y) (j, y) * v j := by
          intro i
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ y) h
        simp_rw [hin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · intro y' _ hy'; refine Finset.sum_eq_zero fun _ _ => by rw [if_neg hy', star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hl, hr]
  rw [hsum, Complex.re_sum]
  refine Finset.sum_nonneg fun y _ => ?_
  exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 (w y))).1

private lemma norm_reindex_le_of_posSemidef {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Nonempty d₁] (e : d₁ ≃ d₂)
    {K : Matrix d₁ d₁ ℂ} (hK : K.PosSemidef) : ‖Matrix.reindex e e K‖ ≤ ‖K‖ := by
  have hsub : (‖K‖ • (1 : Matrix d₁ d₁ ℂ) - K).PosSemidef := posSemidef_norm_sub_self hK
  have hsub' := reindex_posSemidef e hsub
  have hre : Matrix.reindex e e (‖K‖ • (1 : Matrix d₁ d₁ ℂ) - K) =
      ‖K‖ • (1 : Matrix d₂ d₂ ℂ) - Matrix.reindex e e K := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply_ne hij,
        Matrix.one_apply_ne (e.symm.injective.ne hij)]
  rw [hre] at hsub'
  exact norm_le_of_posSemidef_sub (reindex_posSemidef e hK) (norm_nonneg K) hsub'

private lemma nu_reindex_kronFun_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] (m k : ℕ)
    (eA : (Fin m → (Fin k → a)) ≃ (Fin (m * k) → a))
    (eB : (Fin m → (Fin k → b)) ≃ (Fin (m * k) → b))
    (Y : Fin m → Matrix (Idx a b k) (Idx a b k) ℂ) :
    let eIdx : (Fin m → Idx a b k) ≃ Idx a b (m * k) :=
      { toFun := fun f => (eA (fun s => (f s).1), eB (fun s => (f s).2))
        invFun := fun (x, y) s => (eA.symm x s, eB.symm y s)
        left_inv := fun f => by ext s; simp; simp
        right_inv := fun ⟨x, y⟩ => by ext; simp; simp }
    nu (Matrix.reindex eIdx eIdx (kronFun Y)) ≤ ∏ s : Fin m, nu (Y s) := by
  intro eIdx
  have hptr : ptraceB (Matrix.reindex eIdx eIdx (kronFun Y) *
      (Matrix.reindex eIdx eIdx (kronFun Y))ᴴ) =
      Matrix.reindex eA eA (kronFun (fun s => ptraceB (Y s * (Y s)ᴴ))) := by
    rw [reindex_conjTranspose', ← reindex_mul', kronFun_conjTranspose, kronFun_mul]
    ext x₁ x₂
    simp only [ptraceB, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, kronFun]
    rw [← eB.sum_comp]
    have hsum_eq : (∑ i : Fin m → Fin k → b, ∏ x : Fin m,
        (Y x * (Y x)ᴴ) (eIdx.symm (x₁, eB i) x) (eIdx.symm (x₂, eB i) x)) =
        ∑ i : Fin m → Fin k → b, ∏ x : Fin m,
          (Y x * (Y x)ᴴ) (eA.symm x₁ x, i x) (eA.symm x₂ x, i x) := by
      refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun x _ => ?_
      simp [eIdx]
    rw [hsum_eq, ← Fintype.prod_sum (fun s ys => (Y s * (Y s)ᴴ) (eA.symm x₁ s, ys) (eA.symm x₂ s, ys))]
  have hW_psd : ∀ s : Fin m, (ptraceB (Y s * (Y s)ᴴ)).PosSemidef := fun s =>
    posSemidef_ptraceB (posSemidef_mul_conjTranspose_same' (Y s))
  have hkron_psd : (kronFun (fun s => ptraceB (Y s * (Y s)ᴴ))).PosSemidef :=
    kronFun_posSemidef hW_psd
  have hms : msqrt (ptraceB (Matrix.reindex eIdx eIdx (kronFun Y) *
      (Matrix.reindex eIdx eIdx (kronFun Y))ᴴ)) =
      Matrix.reindex eA eA (kronFun (fun s => msqrt (ptraceB (Y s * (Y s)ᴴ)))) := by
    rw [hptr, msqrt_eq_mpow_half (reindex_posSemidef eA hkron_psd), reindex_mpow eA hkron_psd,
      kronFun_mpow hW_psd (1 / 2)]
    apply congrArg (Matrix.reindex eA eA)
    apply congrArg kronFun
    funext s
    exact (msqrt_eq_mpow_half (hW_psd s)).symm
  unfold nu
  rw [hms]
  have hclm : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (M : Matrix γ γ ℂ),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ = ‖M‖ := fun M => by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hclm]
  have h1 : ‖Matrix.reindex eA eA (kronFun (fun s => msqrt (ptraceB (Y s * (Y s)ᴴ))))‖ ≤
      ‖kronFun (fun s => msqrt (ptraceB (Y s * (Y s)ᴴ)))‖ := by
    refine norm_reindex_le_of_posSemidef eA (kronFun_posSemidef fun s => ?_)
    rw [msqrt_eq_mpow_half (hW_psd s)]; exact mpow_posSemidef (hW_psd s) (1 / 2)
  have h2 : ‖kronFun (fun s => msqrt (ptraceB (Y s * (Y s)ᴴ)))‖ ≤
      ∏ s : Fin m, ‖msqrt (ptraceB (Y s * (Y s)ᴴ))‖ := by
    refine kronFun_norm_le fun s => ?_
    rw [msqrt_eq_mpow_half (hW_psd s)]; exact mpow_posSemidef (hW_psd s) (1 / 2)
  refine h1.trans (h2.trans_eq ?_)
  refine Finset.prod_congr rfl fun s _ => (hclm _).symm

private lemma lemma_5_3_mk_bound {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] {N M : MatrixMap a b ℂ} (hN : IsCPTP N) (hM : IsCPTP M)
    {k : ℕ} (hk : 1 ≤ k) {ι : Type} [Fintype ι] (X : ι → Matrix (Idx a b k) (Idx a b k) ℂ)
    (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, X i = msqrt (choiPow N k))
    (hdom : ∀ i, (lam i • choiPow M k - X i * (X i)ᴴ).PosSemidef)
    {p : ℝ} (hp : 1 < p) (m : ℕ) (_hm : 1 ≤ m)
    (r : ℕ) (ψ : Fin (r + 1) × (Fin m → a) → ℂ) (hψ : IsUnitVec ψ) :
    let ρ := idTensor (Fin (r + 1)) (tensorPow N m) (pureState ψ)
    let σ := idTensor (Fin (r + 1)) (tensorPow M m) (pureState ψ)
    0 < sandwichedTrace p ρ σ ∧ SuppLE ρ σ ∧
      sandwichedTrace p ρ σ ^ ((k : ℝ) / (2 * p)) ≤
        (∑ i, lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p)) ^ m := by
  intro ρ σ
  have : Nonempty b := nonempty_output_of_tp hN.2
  have hC_choi : ∃ C : ℝ, 0 < C ∧ (C • choiAB M - choiAB N).PosSemidef := by
    have ⟨hC, hdom_k⟩ := posSemidef_choiPow_dom_of_hsum_hdom hN hM X lam hlam hsum hdom
    exact ⟨_, hC, posSemidef_choiAB_dom_of_choiPow_dom hN hM hk hC.le hdom_k⟩
  rcases hC_choi with ⟨C₀, hC₀_pos, hdom_AB⟩
  have hρ_psd : ρ.PosSemidef := by
    have hid := idTensor_pureState_eq (tensorPow N m) ψ
    dsimp at hid
    dsimp [ρ]; rw [hid, choiAB_tensorPow_eq]
    exact (choiPow_posSemidef_of_CP hN.1 m).mul_mul_conjTranspose_same _
  have hσ_psd : σ.PosSemidef := by
    have hid := idTensor_pureState_eq (tensorPow M m) ψ
    dsimp at hid
    dsimp [σ]; rw [hid, choiAB_tensorPow_eq]
    exact (choiPow_posSemidef_of_CP hM.1 m).mul_mul_conjTranspose_same _
  have hρ_tr : ρ.trace = 1 := trace_idTensor_tensorPow_pureState hN.2 m r hψ
  have hdom_m : (C₀ ^ m • σ - ρ).PosSemidef := by
    let Mψ : Matrix (Fin (r + 1) × (Fin m → b)) (Idx a b m) ℂ :=
      Matrix.of fun (u, y) (x, y') => if y = y' then ψ (u, x) else 0
    have hidN := idTensor_pureState_eq (tensorPow N m) ψ
    have hidM := idTensor_pureState_eq (tensorPow M m) ψ
    dsimp at hidN hidM
    have hρ_eq : ρ = Mψ * choiPow N m * Mψᴴ := by
      dsimp [ρ]; rw [hidN, choiAB_tensorPow_eq]
    have hσ_eq : σ = Mψ * choiPow M m * Mψᴴ := by
      dsimp [σ]; rw [hidM, choiAB_tensorPow_eq]
    rw [hρ_eq, hσ_eq]
    have hsub : C₀ ^ m • (Mψ * choiPow M m * Mψᴴ) - Mψ * choiPow N m * Mψᴴ =
        Mψ * (C₀ ^ m • choiPow M m - choiPow N m) * Mψᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsub]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ Mψ
    let e : (Fin m → a × b) ≃ Idx a b m :=
      { toFun := fun q => (fun i => (q i).1, fun i => (q i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hN_kron : choiPow N m = Matrix.reindex e e (kronFun (fun _ : Fin m => choiAB N)) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp [choiPow, prodChoi, kronFun, Matrix.reindex_apply, Matrix.submatrix_apply, e]
    have hM_kron : choiPow M m = Matrix.reindex e e (kronFun (fun _ : Fin m => choiAB M)) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp [choiPow, prodChoi, kronFun, Matrix.reindex_apply, Matrix.submatrix_apply, e]
    rw [hN_kron, hM_kron]
    have hdiff : C₀ ^ m • Matrix.reindex e e (kronFun (fun _ : Fin m => choiAB M)) -
        Matrix.reindex e e (kronFun (fun _ : Fin m => choiAB N)) =
        Matrix.reindex e e (kronFun (fun _ : Fin m => C₀ • choiAB M) -
          kronFun (fun _ : Fin m => choiAB N)) := by
      rw [kronFun_smul_fun]
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hdiff]
    exact reindex_posSemidef e (kronFun_posSemidef_le
      (fun _ => choiAB_posSemidef_of_CP hN.1) (fun _ => hdom_AB))
  have hsupp : SuppLE ρ σ := suppLE_of_posSemidef_dom hρ_psd hσ_psd hdom_m
  have hq_pos : 0 < sandwichedTrace p ρ σ := sandwichedTrace_pos_of_suppLE hρ_psd hσ_psd hρ_tr hsupp hp
  refine ⟨hq_pos, hsupp, ?_⟩
  let r' := (r + 1) ^ k - 1
  let eR : (Fin k → Fin (r + 1)) ≃ Fin (r' + 1) :=
    Fintype.equivFinOfCardEq (by
      simp [r', Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos r))])
  let eM : (Fin k × Fin m) ≃ Fin (m * k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k m))
  let ψk : Fin (r' + 1) × (Fin (m * k) → a) → ℂ := fun (u', x) =>
    ∏ t : Fin k, ψ (eR.symm u' t, fun j => x (eM (t, j)))
  let eOut : (Fin k → Fin (r + 1) × (Fin m → b)) ≃ Fin (r' + 1) × (Fin (m * k) → b) :=
    { toFun := fun f => (eR (fun t => (f t).1), fun z => (f (eM.symm z).1).2 (eM.symm z).2)
      invFun := fun (u', y') t => (eR.symm u' t, fun j => y' (eM (t, j)))
      left_inv := fun f => by ext t; simp; simp
      right_inv := fun ⟨u', y'⟩ => by ext; simp; simp }
  have hN_k := idTensor_kron_pureState N m k r ψ hψ
  have hM_k := idTensor_kron_pureState M m k r ψ hψ
  let ρk := idTensor (Fin (r' + 1)) (tensorPow N (m * k)) (pureState ψk)
  let σk := idTensor (Fin (r' + 1)) (tensorPow M (m * k)) (pureState ψk)
  have hψk_unit : IsUnitVec ψk := hN_k.1
  have hρk_eq : ρk = Matrix.reindex eOut eOut (kronFun (fun _ : Fin k => ρ)) := hN_k.2
  have hσk_eq : σk = Matrix.reindex eOut eOut (kronFun (fun _ : Fin k => σ)) := hM_k.2
  have hQ_eq : sandwichedTrace p ρk σk = sandwichedTrace p ρ σ ^ k := by
    rw [hρk_eq, hσk_eq]
    rw [sandwichedTrace_reindex eOut (kronFun_posSemidef fun _ => hρ_psd)
      (kronFun_posSemidef fun _ => hσ_psd)]
    exact kronFun_sandwichedTrace hρ_psd hσ_psd p
  have hρk_psd : ρk.PosSemidef := by
    rw [hρk_eq]; exact reindex_posSemidef eOut (kronFun_posSemidef fun _ => hρ_psd)
  have hσk_psd : σk.PosSemidef := by
    rw [hσk_eq]; exact reindex_posSemidef eOut (kronFun_posSemidef fun _ => hσ_psd)
  let Q : ℝ := sandwichedTrace p ρk σk
  have hQ_pos : 0 < Q := by dsimp [Q]; rw [hQ_eq]; exact pow_pos hq_pos k
  let s : ℝ := (1 - p) / (2 * p)
  let A : Matrix (Fin (r' + 1) × (Fin (m * k) → b)) (Fin (r' + 1) × (Fin (m * k) → b)) ℂ :=
    mpow σk s * ρk * mpow σk s
  have hσks_psd : (mpow σk s).PosSemidef := mpow_posSemidef hσk_psd s
  have hA_psd : A.PosSemidef := by
    have h := hρk_psd.mul_mul_conjTranspose_same (mpow σk s)
    rwa [hσks_psd.1.eq] at h
  have hQ_trace : Q = (mpow A p).trace.re := rfl
  let B := Q ^ ((1 - p) / p) • mpow A (p - 1)
  have hB_psd : B.PosSemidef :=
    (mpow_posSemidef hA_psd (p - 1)).smul (Real.rpow_nonneg hQ_pos.le _)
  have hB_holder : (mpow B (p / (p - 1))).trace.re = 1 := by
    dsimp [B]
    rw [mpow_smul_nonneg (mpow_posSemidef hA_psd (p - 1)) (Real.rpow_nonneg hQ_pos.le _)
      (div_ne_zero (by linarith) (by linarith)),
      mpow_mul' hA_psd (p - 1) (p / (p - 1))]
    have hexp1 : (p - 1) * (p / (p - 1)) = p := by field_simp [show p - 1 ≠ 0 by linarith]
    have hexp2 : (Q ^ ((1 - p) / p)) ^ (p / (p - 1)) = Q⁻¹ := by
      rw [← Real.rpow_mul hQ_pos.le]
      have hmul : ((1 - p) / p) * (p / (p - 1)) = -1 := by
        field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring
      rw [hmul, Real.rpow_neg_one]
    rw [hexp1, hexp2, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← hQ_trace]
    exact inv_mul_cancel₀ hQ_pos.ne'
  have hBA_trace : (B * A).trace.re = Q ^ (1 / p) := by
    dsimp [B]
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have hAA : mpow A (p - 1) * A = mpow A p := by
      conv_lhs => rhs; rw [← mpow_one_eq hA_psd]
      rw [← mpow_add_nz hA_psd (by linarith) (by norm_num) (by linarith)]
      congr 1; ring
    rw [hAA, ← hQ_trace]
    conv_lhs => rhs; rw [← Real.rpow_one Q]
    rw [← Real.rpow_add hQ_pos]
    congr 1; field_simp [show p ≠ 0 by linarith]; ring
  let eA : (Fin m → Fin k → a) ≃ (Fin (m * k) → a) :=
    { toFun := fun g z => g (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
      invFun := fun x s j => x (finProdFinEquiv (s, j))
      left_inv := fun g => by ext s j; simp
      right_inv := fun x => by ext z; exact congrArg x (finProdFinEquiv.apply_symm_apply z) }
  let eB : (Fin m → Fin k → b) ≃ (Fin (m * k) → b) :=
    { toFun := fun g z => g (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
      invFun := fun y s j => y (finProdFinEquiv (s, j))
      left_inv := fun g => by ext s j; simp
      right_inv := fun y => by ext z; exact congrArg y (finProdFinEquiv.apply_symm_apply z) }
  let eIdx : (Fin m → Idx a b k) ≃ Idx a b (m * k) :=
    { toFun := fun f => (eA (fun s => (f s).1), eB (fun s => (f s).2))
      invFun := fun (x, y) s => (eA.symm x s, eB.symm y s)
      left_inv := fun f => by ext s; simp; simp
      right_inv := fun ⟨x, y⟩ => by
        ext z
        · exact congrArg x (finProdFinEquiv.apply_symm_apply z)
        · exact congrArg y (finProdFinEquiv.apply_symm_apply z) }
  let XI : (Fin m → ι) → Matrix (Idx a b (m * k)) (Idx a b (m * k)) ℂ :=
    fun I => Matrix.reindex eIdx eIdx (kronFun (fun s => X (I s)))
  let lamI : (Fin m → ι) → ℝ := fun I => ∏ s : Fin m, lam (I s)
  have hchoi_mk : ∀ E : MatrixMap a b ℂ,
      choiPow E (m * k) = Matrix.reindex eIdx eIdx (kronFun (fun _ : Fin m => choiPow E k)) := by
    intro E
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [choiPow, prodChoi, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, kronFun]
    rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
    simp [eIdx, eA, eB]
  have hXI_sum : ∑ I : Fin m → ι, XI I = msqrt (choiPow N (m * k)) := by
    have h1 : (∑ I : Fin m → ι, XI I) = Matrix.reindex eIdx eIdx (kronFun (fun _ : Fin m => ∑ i : ι, X i)) := by
      rw [kronFun_sum X]
      ext i j; simp [Matrix.sum_apply, XI, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [h1, hsum, msqrt_eq_mpow_half (choiPow_posSemidef_of_CP hN.1 k),
      ← kronFun_mpow (fun _ : Fin m => choiPow_posSemidef_of_CP hN.1 k) (1 / 2),
      ← reindex_mpow eIdx (kronFun_posSemidef fun _ : Fin m => choiPow_posSemidef_of_CP hN.1 k),
      ← hchoi_mk N, ← msqrt_eq_mpow_half (choiPow_posSemidef_of_CP hN.1 (m * k))]
  have hlamI_pos : ∀ I, 0 < lamI I := fun I => Finset.prod_pos fun s _ => hlam (I s)
  have hXI_dom : ∀ I : Fin m → ι, (lamI I • choiPow M (m * k) - XI I * (XI I)ᴴ).PosSemidef := by
    intro I
    have hXI_conj : XI I * (XI I)ᴴ = Matrix.reindex eIdx eIdx (kronFun (fun s => X (I s) * (X (I s))ᴴ)) := by
      change Matrix.reindex eIdx eIdx (kronFun (fun s => X (I s))) *
          (Matrix.reindex eIdx eIdx (kronFun (fun s => X (I s))))ᴴ = _
      rw [reindex_conjTranspose', ← reindex_mul', kronFun_conjTranspose, kronFun_mul]
    rw [hchoi_mk M, hXI_conj]
    have hdiff : lamI I • Matrix.reindex eIdx eIdx (kronFun (fun _ : Fin m => choiPow M k)) -
        Matrix.reindex eIdx eIdx (kronFun (fun s => X (I s) * (X (I s))ᴴ)) =
        Matrix.reindex eIdx eIdx (kronFun (fun s => lam (I s) • choiPow M k) -
          kronFun (fun s => X (I s) * (X (I s))ᴴ)) := by
      dsimp [lamI]
      rw [kronFun_smul_fun]
      ext i j; simp [Matrix.submatrix_apply]
    rw [hdiff]
    exact reindex_posSemidef eIdx (kronFun_posSemidef_le
      (fun s => posSemidef_mul_conjTranspose_same' (X (I s)))
      (fun s => hdom (I s)))
  let Mψ' : Matrix (Fin (r' + 1) × (Fin (m * k) → b)) (Idx a b (m * k)) ℂ :=
    Matrix.of fun (u, y) (x, y') => if y = y' then ψk (u, x) else 0
  have hρk_Mψ : ρk = Mψ' * choiPow N (m * k) * Mψ'ᴴ := by
    have hid := idTensor_pureState_eq (tensorPow N (m * k)) ψk
    dsimp at hid
    dsimp [ρk]; rw [hid, choiAB_tensorPow_eq]
  have hσk_Mψ : σk = Mψ' * choiPow M (m * k) * Mψ'ᴴ := by
    have hid := idTensor_pureState_eq (tensorPow M (m * k)) ψk
    dsimp at hid
    dsimp [σk]; rw [hid, choiAB_tensorPow_eq]
  let TI : (Fin m → ι) → Matrix (Fin (r' + 1) × (Fin (m * k) → b)) (Idx a b (m * k)) ℂ :=
    fun I => Mψ' * XI I
  let CI : (Fin m → ι) → Matrix (Fin (r' + 1) × (Fin (m * k) → b)) (Idx a b (m * k)) ℂ :=
    fun I => msqrt B * mpow σk s * TI I
  have hB_sq : msqrt B * msqrt B = B := by
    rw [msqrt_eq_mpow_half hB_psd, ← mpow_add_nz hB_psd (by norm_num) (by norm_num) (by norm_num)]
    norm_num; exact mpow_one_eq hB_psd
  have hmsB_herm : (msqrt B).IsHermitian := by
    have h := mpow_posSemidef hB_psd (1 / 2)
    rw [← msqrt_eq_mpow_half hB_psd] at h
    exact h.1
  have hCsum_eq : ((∑ I : Fin m → ι, CI I) * (∑ I : Fin m → ι, CI I)ᴴ).trace.re = Q ^ (1 / p) := by
    have hsumC : ∑ I : Fin m → ι, CI I = msqrt B * mpow σk s * (Mψ' * msqrt (choiPow N (m * k))) := by
      dsimp [CI, TI]
      simp_rw [Matrix.mul_assoc]
      rw [← Matrix.mul_sum, ← Matrix.mul_sum, ← Matrix.mul_sum, hXI_sum]
    rw [hsumC]
    have hN_sq : msqrt (choiPow N (m * k)) * (msqrt (choiPow N (m * k)))ᴴ = choiPow N (m * k) := by
      have hNmk := choiPow_posSemidef_of_CP hN.1 (m * k)
      have hms := mpow_posSemidef hNmk (1 / 2)
      rw [← msqrt_eq_mpow_half hNmk] at hms
      rw [hms.1.eq, msqrt_eq_mpow_half hNmk, ← mpow_add_nz hNmk (by norm_num) (by norm_num) (by norm_num)]
      norm_num; exact mpow_one_eq hNmk
    have hprod : (msqrt B * mpow σk s * (Mψ' * msqrt (choiPow N (m * k)))) *
        (msqrt B * mpow σk s * (Mψ' * msqrt (choiPow N (m * k))))ᴴ = msqrt B * A * msqrt B := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hmsB_herm.eq, hσks_psd.1.eq]
      calc msqrt B * mpow σk s * (Mψ' * msqrt (choiPow N (m * k))) *
            ((msqrt (choiPow N (m * k)))ᴴ * Mψ'ᴴ * (mpow σk s * msqrt B))
        _ = msqrt B * (mpow σk s * (Mψ' * (msqrt (choiPow N (m * k)) * (msqrt (choiPow N (m * k)))ᴴ) * Mψ'ᴴ) *
              mpow σk s) * msqrt B := by simp only [Matrix.mul_assoc]
        _ = msqrt B * A * msqrt B := by rw [hN_sq, ← hρk_Mψ]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB_sq, hBA_trace]
  have hsqrt_ineq : Q ^ (1 / (2 * p)) ≤ ∑ I : Fin m → ι, Real.sqrt ((CI I * (CI I)ᴴ).trace.re) := by
    have hq_sqrt : Q ^ (1 / (2 * p)) = Real.sqrt (Q ^ (1 / p)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]
      congr 1; ring
    rw [hq_sqrt, ← hCsum_eq]
    exact sqrt_trace_mul_conjTranspose_sum_le CI
  have hterm_le : ∀ I : Fin m → ι, Real.sqrt ((CI I * (CI I)ᴴ).trace.re) ≤
      lamI I ^ ((p - 1) / (2 * p)) * nu (XI I) ^ (1 / p) := by
    intro I
    let DI := mpow σk s * (TI I * (TI I)ᴴ) * mpow σk s
    have hTI_psd : (TI I * (TI I)ᴴ).PosSemidef := posSemidef_mul_conjTranspose_same' (TI I)
    have hDI_psd : DI.PosSemidef := by
      have h := hTI_psd.mul_mul_conjTranspose_same (mpow σk s)
      rwa [hσks_psd.1.eq] at h
    have hCI_eq : (CI I * (CI I)ᴴ).trace.re = (B * DI).trace.re := by
      have hprod : CI I * (CI I)ᴴ = msqrt B * DI * msqrt B := by
        dsimp [CI, DI]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul (msqrt B), hmsB_herm.eq, hσks_psd.1.eq]
        simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB_sq]
    rw [hCI_eq]
    have hholder := trace_mul_le_holder hB_psd hDI_psd (hp := hp)
    rw [hB_holder, Real.one_rpow, one_mul] at hholder
    let ZI := mpow σk (-1 / 2) * (TI I * (TI I)ᴴ) * mpow σk (-1 / 2)
    have hσk_nh_psd : (mpow σk (-1 / 2)).PosSemidef := mpow_posSemidef hσk_psd (-1 / 2)
    have hZI_psd : ZI.PosSemidef := by
      have h := hTI_psd.mul_mul_conjTranspose_same (mpow σk (-1 / 2))
      rwa [hσk_nh_psd.1.eq] at h
    have hσk_split : mpow σk s = mpow σk (1 / (2 * p)) * mpow σk (-1 / 2) := by
      have hs_eq : s = 1 / (2 * p) + (-1 / 2) := by dsimp [s]; field_simp [show p ≠ 0 by linarith]; ring
      rw [hs_eq]
      exact mpow_add_nz hσk_psd (by positivity) (by norm_num) (by
        rw [← hs_eq]; dsimp [s]; exact div_ne_zero (by linarith) (by linarith))
    have hσk_split' : mpow σk s = mpow σk (-1 / 2) * mpow σk (1 / (2 * p)) := by
      have hs_eq : s = (-1 / 2) + 1 / (2 * p) := by dsimp [s]; field_simp [show p ≠ 0 by linarith]; ring
      rw [hs_eq]
      exact mpow_add_nz hσk_psd (by norm_num) (by positivity) (by
        rw [← hs_eq]; dsimp [s]; exact div_ne_zero (by linarith) (by linarith))
    have hDI_eq : DI = mpow σk (1 / (2 * p)) * ZI * mpow σk (1 / (2 * p)) := by
      dsimp [DI, ZI]
      conv_lhs => lhs; lhs; rw [hσk_split]
      conv_lhs => rhs; rw [hσk_split']
      simp only [Matrix.mul_assoc]
    have halt : (mpow DI p).trace.re ≤ (σk * mpow ZI p).trace.re := by
      rw [hDI_eq]
      exact araki_lieb_thirring hσk_psd hZI_psd hp
    let P := mpow σk (-1 / 2) * σk * mpow σk (-1 / 2)
    have hP_proj := mpow_neg_half_proj hσk_psd
    have hZI_dom : (lamI I • 1 - ZI).PosSemidef := by
      have hconj := (hXI_dom I).mul_mul_conjTranspose_same (mpow σk (-1 / 2) * Mψ')
      have hZ_eq : (mpow σk (-1 / 2) * Mψ') * (lamI I • choiPow M (m * k) - XI I * (XI I)ᴴ) *
          (mpow σk (-1 / 2) * Mψ')ᴴ = lamI I • P - ZI := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.conjTranspose_mul, hσk_nh_psd.1.eq]
        congr 1
        · dsimp [P]; rw [hσk_Mψ]; simp only [Matrix.mul_assoc]
        · dsimp [ZI, TI]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hZ_eq] at hconj
      have hsplit : lamI I • (1 : Matrix (Fin (r' + 1) × (Fin (m * k) → b)) _ ℂ) - ZI =
          lamI I • (1 - P) + (lamI I • P - ZI) := by
        rw [smul_sub]; abel
      rw [hsplit]
      exact (hP_proj.2.smul (hlamI_pos I).le).add hconj
    have hZIp_dom : (lamI I ^ (p - 1) • ZI - mpow ZI p).PosSemidef :=
      posSemidef_mpow_le_smul hZI_psd (hlamI_pos I).le hp hZI_dom
    have htr1 : (σk * mpow ZI p).trace.re ≤ lamI I ^ (p - 1) * (σk * ZI).trace.re := by
      have h := trace_le_of_posSemidef_sub hσk_psd hZIp_dom
      rwa [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at h
    have htr2 : (σk * ZI).trace.re ≤ (TI I * (TI I)ᴴ).trace.re := by
      have hcyc : (σk * ZI).trace = ((TI I * (TI I)ᴴ) * P).trace := by
        dsimp [ZI, P]
        calc (σk * (mpow σk (-1 / 2) * (TI I * (TI I)ᴴ) * mpow σk (-1 / 2))).trace
          _ = ((mpow σk (-1 / 2) * (TI I * (TI I)ᴴ) * mpow σk (-1 / 2)) * σk).trace :=
              Matrix.trace_mul_comm _ _
          _ = (mpow σk (-1 / 2) * ((TI I * (TI I)ᴴ) * mpow σk (-1 / 2) * σk)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (((TI I * (TI I)ᴴ) * mpow σk (-1 / 2) * σk) * mpow σk (-1 / 2)).trace :=
              Matrix.trace_mul_comm _ _
          _ = ((TI I * (TI I)ᴴ) * (mpow σk (-1 / 2) * σk * mpow σk (-1 / 2))).trace := by
              simp only [Matrix.mul_assoc]
      rw [hcyc]
      have h1P := trace_le_of_posSemidef_sub hTI_psd hP_proj.2
      rwa [Matrix.mul_one] at h1P
    have htr3 : (TI I * (TI I)ᴴ).trace.re ≤ nu (XI I) ^ 2 := by
      let Kψ : Matrix (Fin (r' + 1)) (Fin (m * k) → a) ℂ := Matrix.of fun u x => ψk (u, x)
      let ρA : Matrix (Fin (m * k) → a) (Fin (m * k) → a) ℂ := Kψᴴ * Kψ
      have hρA_psd : ρA.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Kψ
      have hρA_tr : ρA.trace = 1 := by
        simp only [ρA, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Kψ,
          Matrix.of_apply]
        rw [Finset.sum_comm]
        have hu : star ψk ⬝ᵥ ψk = 1 := hψk_unit
        rw [← hu, dotProduct, Fintype.sum_prod_type]
        simp [Pi.star_apply]
      have hTI_tr : (TI I * (TI I)ᴴ).trace.re = (ρA * ptraceB (XI I * (XI I)ᴴ)).trace.re := by
        congr 1
        dsimp [TI]
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (Mψ' * XI I)]
        have hM_mul : (Mψ' * (XI I * (XI I)ᴴ) * Mψ'ᴴ).trace =
            (ρA * ptraceB (XI I * (XI I)ᴴ)).trace := by
          let H := XI I * (XI I)ᴴ
          change (Mψ' * H * Mψ'ᴴ).trace = (ρA * ptraceB H).trace
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Mψ', ρA, Kψ, ptraceB, Matrix.of_apply]
          rw [Fintype.sum_prod_type]
          have hin : ∀ u : Fin (r' + 1), ∀ y : Fin (m * k) → b,
              (∑ x : Idx a b (m * k),
                (∑ x_1 : Idx a b (m * k),
                  (if y = x_1.2 then ψk (u, x_1.1) else 0) * H x_1 x) *
                  star (if y = x.2 then ψk (u, x.1) else 0)) =
              ∑ x₁ : Fin (m * k) → a, ∑ x₂ : Fin (m * k) → a,
                star (ψk (u, x₂)) * ψk (u, x₁) * H (x₁, y) (x₂, y) := by
            intro u y
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
            · simp only [↓reduceIte]
              have hc : ∀ x₂ : Fin (m * k) → a,
                  (∑ x_1 : Idx a b (m * k), (if y = x_1.2 then ψk (u, x_1.1) else 0) * H x_1 (x₂, y)) =
                  ∑ x₁ : Fin (m * k) → a, ψk (u, x₁) * H (x₁, y) (x₂, y) := by
                intro x₂
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
                · simp
                · intro y0 _ hy0; simp [hy0.symm]
                · intro h; exact absurd (Finset.mem_univ y) h
              simp_rw [hc, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
            · intro y0 _ hy0; refine Finset.sum_eq_zero fun _ _ => by simp [hy0.symm]
            · intro h; exact absurd (Finset.mem_univ y) h
          simp_rw [hin]
          calc ∑ u : Fin (r' + 1), ∑ y : Fin (m * k) → b, ∑ x₁ : Fin (m * k) → a, ∑ x₂ : Fin (m * k) → a,
                star (ψk (u, x₂)) * ψk (u, x₁) * H (x₁, y) (x₂, y)
            _ = ∑ x₂ : Fin (m * k) → a, ∑ x₁ : Fin (m * k) → a,
                  (∑ u : Fin (r' + 1), star (ψk (u, x₂)) * ψk (u, x₁)) *
                    (∑ y : Fin (m * k) → b, H (x₁, y) (x₂, y)) := by
                have hL : (∑ u : Fin (r' + 1), ∑ y : Fin (m * k) → b, ∑ x₁ : Fin (m * k) → a, ∑ x₂ : Fin (m * k) → a,
                    star (ψk (u, x₂)) * ψk (u, x₁) * H (x₁, y) (x₂, y)) =
                    ∑ p : (Fin (r' + 1) × (Fin (m * k) → b)) × ((Fin (m * k) → a) × (Fin (m * k) → a)),
                      star (ψk (p.1.1, p.2.2)) * ψk (p.1.1, p.2.1) * H (p.2.1, p.1.2) (p.2.2, p.1.2) := by
                  simp only [Fintype.sum_prod_type]
                have hR : (∑ x₂ : Fin (m * k) → a, ∑ x₁ : Fin (m * k) → a,
                    (∑ u : Fin (r' + 1), star (ψk (u, x₂)) * ψk (u, x₁)) *
                      (∑ y : Fin (m * k) → b, H (x₁, y) (x₂, y))) =
                    ∑ q : ((Fin (m * k) → a) × (Fin (m * k) → a)) × (Fin (r' + 1) × (Fin (m * k) → b)),
                      star (ψk (q.2.1, q.1.1)) * ψk (q.2.1, q.1.2) * H (q.1.2, q.2.2) (q.1.1, q.2.2) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  simp only [Fintype.sum_prod_type]
                let eSwap : (Fin (r' + 1) × (Fin (m * k) → b)) × ((Fin (m * k) → a) × (Fin (m * k) → a)) ≃
                    ((Fin (m * k) → a) × (Fin (m * k) → a)) × (Fin (r' + 1) × (Fin (m * k) → b)) :=
                  (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))
                rw [hL, hR]
                exact eSwap.sum_comp (fun q => star (ψk (q.2.1, q.1.1)) * ψk (q.2.1, q.1.2) *
                  H (q.1.2, q.2.2) (q.1.1, q.2.2))
            _ = ∑ i : Fin (m * k) → a, ∑ j : Fin (m * k) → a,
                  (∑ x : Fin (r' + 1), star (ψk (x, i)) * ψk (x, j)) * ∑ k : Fin (m * k) → b, H (j, k) (i, k) := rfl
        simpa only [Matrix.mul_assoc] using hM_mul
      rw [hTI_tr]
      exact trace_mul_le_norm_msqrt hρA_psd hρA_tr (posSemidef_ptraceB (posSemidef_mul_conjTranspose_same' (XI I)))
    have hD_tr_nn : 0 ≤ (mpow DI p).trace.re :=
      (Complex.le_def.mp (mpow_posSemidef hDI_psd p).trace_nonneg).1
    have hD_tr_le : (mpow DI p).trace.re ≤ lamI I ^ (p - 1) * nu (XI I) ^ 2 :=
      halt.trans (htr1.trans (mul_le_mul_of_nonneg_left (htr2.trans htr3) (Real.rpow_nonneg (hlamI_pos I).le _)))
    have hB_D_nn : 0 ≤ (B * DI).trace.re := trace_mul_nonneg_of_posSemidef hB_psd hDI_psd
    have hnu_nn : 0 ≤ nu (XI I) := norm_nonneg _
    calc Real.sqrt ((B * DI).trace.re)
      _ ≤ Real.sqrt (((mpow DI p).trace.re) ^ (1 / p)) := Real.sqrt_le_sqrt hholder
      _ ≤ Real.sqrt ((lamI I ^ (p - 1) * nu (XI I) ^ 2) ^ (1 / p)) :=
          Real.sqrt_le_sqrt (Real.rpow_le_rpow hD_tr_nn hD_tr_le (by positivity))
      _ = lamI I ^ ((p - 1) / (2 * p)) * nu (XI I) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (hlamI_pos I).le _) (sq_nonneg _),
            Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (hlamI_pos I).le _) _)
              (Real.rpow_nonneg (sq_nonneg _) _),
            ← Real.rpow_mul (hlamI_pos I).le, ← Real.rpow_mul (hlamI_pos I).le,
            ← Real.rpow_natCast (nu (XI I)) 2, ← Real.rpow_mul hnu_nn, ← Real.rpow_mul hnu_nn]
          congr 2 <;> ring
  have hfinal_sum : Q ^ (1 / (2 * p)) ≤
      (∑ i : ι, lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p)) ^ m := by
    calc Q ^ (1 / (2 * p))
      _ ≤ ∑ I : Fin m → ι, Real.sqrt ((CI I * (CI I)ᴴ).trace.re) := hsqrt_ineq
      _ ≤ ∑ I : Fin m → ι, lamI I ^ ((p - 1) / (2 * p)) * nu (XI I) ^ (1 / p) :=
          Finset.sum_le_sum fun I _ => hterm_le I
      _ ≤ ∑ I : Fin m → ι, ∏ s : Fin m, (lam (I s) ^ ((p - 1) / (2 * p)) * nu (X (I s)) ^ (1 / p)) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hnu_prod : nu (XI I) ≤ ∏ s : Fin m, nu (X (I s)) :=
            nu_reindex_kronFun_le m k eA eB (fun s => X (I s))
          have hlam_prod : lamI I ^ ((p - 1) / (2 * p)) = ∏ s : Fin m, lam (I s) ^ ((p - 1) / (2 * p)) := by
            dsimp [lamI]
            exact (Real.finsetProd_rpow Finset.univ (fun s => lam (I s))
              (fun s _ => (hlam (I s)).le) ((p - 1) / (2 * p))).symm
          have hnu_pow : nu (XI I) ^ (1 / p) ≤ ∏ s : Fin m, nu (X (I s)) ^ (1 / p) := by
            calc nu (XI I) ^ (1 / p)
              _ ≤ (∏ s : Fin m, nu (X (I s))) ^ (1 / p) :=
                  Real.rpow_le_rpow (norm_nonneg _) hnu_prod (by positivity)
              _ = ∏ s : Fin m, nu (X (I s)) ^ (1 / p) :=
                  (Real.finsetProd_rpow Finset.univ (fun s => nu (X (I s)))
                    (fun s _ => norm_nonneg _) (1 / p)).symm
          calc lamI I ^ ((p - 1) / (2 * p)) * nu (XI I) ^ (1 / p)
            _ ≤ (∏ s : Fin m, lam (I s) ^ ((p - 1) / (2 * p))) * ∏ s : Fin m, nu (X (I s)) ^ (1 / p) := by
                rw [hlam_prod]
                exact mul_le_mul_of_nonneg_left hnu_pow
                  (Finset.prod_nonneg fun s _ => Real.rpow_nonneg (hlam (I s)).le _)
            _ = ∏ s : Fin m, (lam (I s) ^ ((p - 1) / (2 * p)) * nu (X (I s)) ^ (1 / p)) :=
                (Finset.prod_mul_distrib).symm
      _ = (∑ i : ι, lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p)) ^ m := by
          rw [← Fintype.prod_sum (fun (_ : Fin m) i => lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p))]
          simp
  dsimp [Q] at hfinal_sum
  rw [hQ_eq, ← Real.rpow_natCast (sandwichedTrace p ρ σ) k, ← Real.rpow_mul hq_pos.le] at hfinal_sum
  simpa [mul_comm, div_eq_mul_inv] using hfinal_sum

private lemma ereal_mul_le_of_pos {c d : ℝ} (hc : 0 < c) {x : EReal} :
    (c : EReal) * x ≤ (d : EReal) ↔ x ≤ ((d / c : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot =>
      have hc0 : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
      simp [EReal.mul_bot_of_pos hc0]
  | coe r =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, mul_comm, le_div_iff₀ hc]
  | top =>
      have hc0 : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
      simp [EReal.mul_top_of_pos hc0]

end

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (k : ℕ) (hk : 1 ≤ k) {ι : Type} [Fintype ι] (X : ι → Matrix (Idx a b k) (Idx a b k) ℂ)
    (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, X i = msqrt (choiPow N k))
    (hdom : ∀ i, (lam i • choiPow M k - X i * (X i)ᴴ).PosSemidef) (p : ℝ) (hp : 1 < p) :
    EReal.exp ((((k : ℝ) * (p - 1) / (2 * p) : ℝ) : EReal) * regDiv p N M) ≤
      ENNReal.ofReal (∑ i, lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p)) := by
  let R : ℝ := ∑ i, lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hc_pos : 0 < (k : ℝ) * (p - 1) / (2 * p) := by positivity
  have h1 : ∀ (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (ψ : Fin (r + 1) × (Fin m → a) → ℂ) (hψ : IsUnitVec ψ),
      0 < R ∧ renyiDiv p (idTensor (Fin (r + 1)) (tensorPow N m) (pureState ψ))
        (idTensor (Fin (r + 1)) (tensorPow M m) (pureState ψ)) ≤
        (((m : ℝ) * Real.log R / ((k : ℝ) * (p - 1) / (2 * p)) : ℝ) : EReal) := by
    intro m hm r ψ hψ
    rcases lemma_5_3_mk_bound hN hM hk X lam hlam hsum hdom hp m hm r ψ hψ with
      ⟨hq_pos, hsupp, hpow_le⟩
    have hm_pos : (0 : ℝ) < m := by positivity
    have hR_pow_pos : 0 < R ^ m := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hpow_le
    have hR_pos : 0 < R := by
      by_contra hRle
      push Not at hRle
      have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (hlam i).le _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hR0 : R = 0 := le_antisymm hRle hR_nn
      rw [hR0, zero_pow (by omega)] at hR_pow_pos
      exact lt_irrefl 0 hR_pow_pos
    refine ⟨hR_pos, ?_⟩
    let ρ := idTensor (Fin (r + 1)) (tensorPow N m) (pureState ψ)
    let σ := idTensor (Fin (r + 1)) (tensorPow M m) (pureState ψ)
    have hren : renyiDiv p ρ σ = ((Real.log (sandwichedTrace p ρ σ) / (p - 1) : ℝ) : EReal) := by
      dsimp [renyiDiv, sandwiched]
      rw [if_neg (by linarith : p ≠ 1), if_neg]
      push Not
      exact ⟨fun _ => hsupp, hq_pos.ne'⟩
    rw [hren]
    have hlog : Real.log (sandwichedTrace p ρ σ ^ ((k : ℝ) / (2 * p))) ≤ Real.log (R ^ m) :=
      Real.log_le_log (Real.rpow_pos_of_pos hq_pos _) hpow_le
    rw [Real.log_rpow hq_pos, Real.log_pow] at hlog
    have hdiv : Real.log (sandwichedTrace p ρ σ) / (p - 1) ≤
        (m : ℝ) * Real.log R / ((k : ℝ) * (p - 1) / (2 * p)) := by
      have hp1 : 0 < p - 1 := by linarith
      rw [div_le_div_iff₀ hp1 hc_pos]
      nlinarith [show ((k : ℝ) / (2 * p)) * Real.log (sandwichedTrace p ρ σ) * (p - 1) =
        Real.log (sandwichedTrace p ρ σ) * ((k : ℝ) * (p - 1) / (2 * p)) by ring]
    exact_mod_cast hdiv
  have hR_pos : 0 < R := by
    let ψ0 : Fin 1 × (Fin 1 → a) → ℂ := fun p =>
      if p.2 = (fun _ => Classical.arbitrary a) then 1 else 0
    have hψ0 : IsUnitVec ψ0 := by
      dsimp [IsUnitVec, dotProduct, ψ0]
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_eq_single (fun _ : Fin 1 => Classical.arbitrary a)]
    exact (h1 1 le_rfl 0 ψ0 hψ0).1
  have hreg : regDiv p N M ≤ ((Real.log R / ((k : ℝ) * (p - 1) / (2 * p)) : ℝ) : EReal) := by
    dsimp [regDiv]
    refine iSup₂_le fun m hm => ?_
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [ereal_mul_le_of_pos (div_pos one_pos hm_pos)]
    dsimp [stabDiv]
    refine iSup₂_le fun r ψ => iSup_le fun hψ => ?_
    have hle := (h1 m hm r ψ hψ).2
    refine hle.trans_eq ?_
    congr 1
    field_simp [hm_pos.ne']
  have hmul : (((k : ℝ) * (p - 1) / (2 * p) : ℝ) : EReal) * regDiv p N M ≤ (Real.log R : EReal) := by
    rw [ereal_mul_le_of_pos hc_pos]
    exact hreg
  calc EReal.exp ((((k : ℝ) * (p - 1) / (2 * p) : ℝ) : EReal) * regDiv p N M)
    _ ≤ EReal.exp (Real.log R : EReal) := EReal.exp_monotone hmul
    _ = ENNReal.ofReal R := by rw [EReal.exp_coe, Real.exp_log hR_pos]
