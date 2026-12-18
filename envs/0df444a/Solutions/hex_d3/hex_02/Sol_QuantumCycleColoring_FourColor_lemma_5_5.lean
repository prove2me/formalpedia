-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:08:40.435758+00:00
-- url     : https://prove2.me/submissions/ac6d2335-c30e-42cd-9923-16c3634f5dbc

import Mathlib
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Theorems.hex_cd.hex_60.Thm_QuantumCycleColoring_FourColor_lemma_4_2

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor
open Matrix

namespace QuantumCycleColoring.FourColor.L55

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The projection matrix acts as the orthogonal projection. -/
lemma projMat_mulVec (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : m → ℂ) :
    projMat U *ᵥ x = (U.starProjection (WithLp.toLp 2 x)).ofLp := by
  have hx : (WithLp.toLp 2 x : EuclideanSpace ℂ m) = ∑ j, x j • EuclideanSpace.single j 1 := by
    ext i
    simp [Pi.single_apply]
  rw [hx, map_sum]
  funext i
  simp only [projMat, Matrix.mulVec, dotProduct, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma projMat_col (U : Submodule ℂ (EuclideanSpace ℂ m)) (j : m) :
    (fun i => projMat U i j) = (U.starProjection (EuclideanSpace.single j 1)).ofLp := by
  funext i
  rfl

lemma projMat_herm (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U)ᴴ = projMat U := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projMat]
  have h := U.inner_starProjection_left_eq_right (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul] at h
  rw [← h]
  simp

lemma projMat_idem (U : Submodule ℂ (EuclideanSpace ℂ m)) : projMat U * projMat U = projMat U := by
  ext i j
  have h := congrFun (projMat_mulVec U (fun i => projMat U i j)) i
  simp only [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply, h]
  have : (WithLp.toLp 2 (fun i => projMat U i j) : EuclideanSpace ℂ m) =
      U.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
  rfl

lemma projMat_mul_of_orth (V W : Submodule ℂ (EuclideanSpace ℂ m)) (h : V ⟂ W) :
    projMat V * projMat W = 0 := by
  ext i j
  have h1 := congrFun (projMat_mulVec V (fun i => projMat W i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1]
  have : (WithLp.toLp 2 (fun i => projMat W i j) : EuclideanSpace ℂ m) =
      W.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, (Submodule.starProjection_apply_eq_zero_iff V).mpr]
  · rfl
  · exact h.symm (W.starProjection_apply_mem _)

lemma projMat_mul_self_of_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (N : Matrix m m ℂ)
    (hN : ∀ j, (WithLp.toLp 2 (fun i => N i j) : EuclideanSpace ℂ m) ∈ U) :
    projMat U * N = N := by
  ext i j
  have h1 := congrFun (projMat_mulVec U (fun i => N i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1, Submodule.starProjection_eq_self_iff.mpr (hN j)]

lemma projMat_psd (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U).PosSemidef := by
  have h : projMat U = (projMat U)ᴴ * projMat U := by
    rw [projMat_herm, projMat_idem]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _


lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

lemma conjM_psd {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma conjM_mul {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    conjM (A * B) = conjM A * conjM B := by
  ext i j
  simp [conjM, Matrix.mul_apply, map_sum]

lemma conjM_one {n : Type} [Fintype n] [DecidableEq n] : conjM (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp [conjM, Matrix.one_apply]

lemma conjM_herm {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : Aᴴ = A) :
    (conjM A)ᴴ = conjM A := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.conjTranspose_apply] at this
  simp only [conjM, Matrix.conjTranspose_apply, Matrix.map_apply, this]

lemma trace_conjM {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    (conjM A).trace = star A.trace := by
  simp [conjM, Matrix.trace, map_sum]

variable {d : Type} [Fintype d] [DecidableEq d]

lemma kron_mulVec_vec (A B X : Matrix d d ℂ) :
    (A ⊗ₖ conjM B) *ᵥ vecM X = vecM (A * X * Bᴴ) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecM,
    conjM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma frob_eq_zero {n : Type} [Fintype n] (X : Matrix n n ℂ) (h : frobNorm X ^ 2 = 0) : X = 0 := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X i j‖ ^ 2))).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X i j‖ ^ 2))).mp h1 j (Finset.mem_univ _)
  simpa using h2

lemma trace_self_mul (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    (Λ * Λ).trace.re = frobNorm Λ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0]
  conv_lhs => rw [show Λ * Λ = Λ * Λᴴ by rw [hΛh]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

end QuantumCycleColoring.FourColor.L55

open QuantumCycleColoring.FourColor.L55

theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1) (hΛpos : Λ.PosDef)
    (hE : energy Λ P = 0) :
    mass Λ P ≤ 1 / 4 := by
  have hΛ := hΛpos.posSemidef
  have hΛh : Λᴴ = Λ := hΛ.1
  obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 P hP Λ hΛ
  have hE2 := hform K M hdec
  -- zero energy: all the products vanish
  have hzero : ∀ k l, Λ * M k * Λ * M l * Λ = 0 := by
    intro k l
    have hsum : ∑ k, ∑ l, frobNorm (Λ * M k * Λ * M l * Λ) ^ 2 = 0 := by rw [← hE2, hE]
    have hnn : ∀ k l, 0 ≤ frobNorm (Λ * M k * Λ * M l * Λ) ^ 2 := fun _ _ => sq_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ =>
      hnn k l)).mp hsum k (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn k l)).mp h1 l (Finset.mem_univ _)
    exact frob_eq_zero _ h2
  have hdet : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛpos.isUnit
  have hNN : ∀ k l, (Λ * M k) * (Λ * M l) = 0 := by
    intro k l
    calc (Λ * M k) * (Λ * M l) = (Λ * M k * Λ * M l * Λ) * Λ⁻¹ := by
          rw [Matrix.mul_assoc (Λ * M k * Λ * M l), Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero k l, Matrix.zero_mul]
  set N : Fin K → Matrix d d ℂ := fun k => Λ * M k with hNdef
  -- the column and row spaces
  set V : Submodule ℂ (EuclideanSpace ℂ d) :=
    ⨆ k, LinearMap.range (Matrix.toEuclideanLin (N k)) with hVdef
  set W : Submodule ℂ (EuclideanSpace ℂ d) :=
    ⨆ k, LinearMap.range (Matrix.toEuclideanLin (N k)ᴴ) with hWdef
  have hcol : ∀ (X : Matrix d d ℂ) (j : d), (WithLp.toLp 2 (fun i => X i j) : EuclideanSpace ℂ d) =
      Matrix.toEuclideanLin X (EuclideanSpace.single j 1) := by
    intro X j
    ext i
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcolV : ∀ k j, (WithLp.toLp 2 (fun i => N k i j) : EuclideanSpace ℂ d) ∈ V := by
    intro k j
    rw [hcol]
    exact (le_iSup (fun k => LinearMap.range (Matrix.toEuclideanLin (N k))) k)
      (LinearMap.mem_range_self _ _)
  have hcolW : ∀ k j, (WithLp.toLp 2 (fun i => (N k)ᴴ i j) : EuclideanSpace ℂ d) ∈ W := by
    intro k j
    rw [hcol]
    exact (le_iSup (fun k => LinearMap.range (Matrix.toEuclideanLin (N k)ᴴ)) k)
      (LinearMap.mem_range_self _ _)
  have hVW : V ⟂ W := by
    rw [hVdef, hWdef, Submodule.isOrtho_iSup_left]
    intro k
    rw [Submodule.isOrtho_iSup_right]
    intro l
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have h0 : Matrix.toEuclideanLin (N l) (Matrix.toEuclideanLin (N k) a) = 0 := by
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [show N l * N k = 0 from hNN l k]
      simp
    rw [h0, inner_zero_left]
  set PV := projMat V with hPV
  set PW := projMat W with hPW
  have hVN : ∀ k, PV * N k = N k := fun k => projMat_mul_self_of_mem V (N k) (hcolV k)
  have hNW : ∀ k, N k * PW = N k := by
    intro k
    have h := projMat_mul_self_of_mem W (N k)ᴴ (hcolW k)
    have h2 := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, projMat_herm, Matrix.conjTranspose_conjTranspose] at h2
  have hVW0 : PV * PW = 0 := projMat_mul_of_orth V W hVW
  have hWV0 : PW * PV = 0 := by
    have h2 := congrArg Matrix.conjTranspose hVW0
    rwa [Matrix.conjTranspose_mul, projMat_herm, projMat_herm, Matrix.conjTranspose_zero] at h2
  -- the operators on the bipartite space
  set L : Matrix (d × d) (d × d) ℂ := Λ ⊗ₖ (1 : Matrix d d ℂ) with hLdef
  have hLh : Lᴴ = L := by
    rw [hLdef, Matrix.conjTranspose_kronecker, hΛh, Matrix.conjTranspose_one]
  set Q := L * P * L with hQdef
  set Pp : Matrix (d × d) (d × d) ℂ := PV ⊗ₖ conjM PW with hPpdef
  have hPph : Ppᴴ = Pp := by
    rw [hPpdef, Matrix.conjTranspose_kronecker, projMat_herm, conjM_herm _ (projMat_herm W)]
  have hLv : ∀ X : Matrix d d ℂ, L *ᵥ vecM X = vecM (Λ * X) := by
    intro X
    have := kron_mulVec_vec Λ (1 : Matrix d d ℂ) X
    rw [conjM_one, Matrix.conjTranspose_one, Matrix.mul_one] at this
    exact this
  have hQ : Q = ∑ k, ketBra (vecM (N k)) := by
    rw [hQdef, hdec, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ketBra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    have h1 : star (vecM (M k)) ᵥ* L = star (L *ᵥ vecM (M k)) := by
      rw [Matrix.star_mulVec, hLh]
    rw [h1, hLv]
  have hPpv : ∀ k, Pp *ᵥ vecM (N k) = vecM (N k) := by
    intro k
    rw [hPpdef, kron_mulVec_vec, projMat_herm, hVN, hNW]
  have hPpQ : Pp * Q = Q := by
    rw [hQ, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ketBra, Matrix.mul_vecMulVec, hPpv]
  have hQPp : Q * Pp = Q := by
    rw [hQ, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ketBra, Matrix.vecMulVec_mul]
    have h1 : star (vecM (N k)) ᵥ* Pp = star (vecM (N k)) := by
      rw [← hPph, ← Matrix.star_mulVec, hPpv]
    rw [h1]
  have hPQP : Pp * Q * Pp = Q := by rw [hPpQ, hQPp]
  -- the mass as a trace against `Q`
  set Y : Matrix (d × d) (d × d) ℂ := (1 : Matrix d d ℂ) ⊗ₖ (conjM Λ * conjM Λ) with hYdef
  have hmass : mass Λ P = (Q * Y).trace.re := by
    rw [mass]
    have h1 : (Λ * Λ) ⊗ₖ (conjM Λ * conjM Λ) = L * Y * L := by
      rw [hLdef, hYdef, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    rw [h1]
    congr 1
    rw [hQdef, show P * (L * Y * L) = (P * (L * Y)) * L by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  set Y1 : Matrix (d × d) (d × d) ℂ := PV ⊗ₖ conjM (PW * (Λ * Λ) * PW) with hY1def
  have hY1 : Pp * Y * Pp = Y1 := by
    rw [hPpdef, hYdef, hY1def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, projMat_idem, conjM_mul, conjM_mul, conjM_mul]
  have htr1 : (Q * Y).trace = (Q * Y1).trace := by
    rw [← hY1]
    conv_lhs => rw [← hPQP]
    rw [show Pp * Q * Pp * Y = Pp * (Q * Pp * Y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  set X1 : Matrix (d × d) (d × d) ℂ := (PV * (Λ * Λ) * PV) ⊗ₖ conjM PW with hX1def
  have hX1 : Pp * (L * L) * Pp = X1 := by
    rw [hPpdef, hLdef, hX1def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, ← conjM_mul, projMat_idem]
  have hdiff : X1 - Q = Pp * (L * (1 - P) * L) * Pp := by
    rw [← hX1]
    conv_lhs => rw [← hPQP]
    rw [hQdef]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hdiffpsd : (X1 - Q).PosSemidef := by
    rw [hdiff]
    have h1 : (L * (1 - P) * L).PosSemidef := by
      have := hPI.mul_mul_conjTranspose_same L
      rwa [hLh] at this
    have := h1.mul_mul_conjTranspose_same Pp
    rwa [hPph] at this
  have hY1psd : Y1.PosSemidef := by
    have h1 : (PW * (Λ * Λ) * PW).PosSemidef := by
      have h2 : PW * (Λ * Λ) * PW = (Λ * PW)ᴴ * (Λ * PW) := by
        rw [Matrix.conjTranspose_mul, projMat_herm, hΛh]
        simp only [Matrix.mul_assoc]
        rfl
      rw [h2]
      exact posSemidef_conjTranspose_mul_self _
    exact (projMat_psd V).kronecker (conjM_psd _ h1)
  have hineq : (Q * Y1).trace.re ≤ (X1 * Y1).trace.re := by
    have := trace_mul_psd (X1 - Q) Y1 hdiffpsd hY1psd
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
    linarith
  have hX1Y1 : (X1 * Y1).trace = (PV * (Λ * Λ)).trace * star ((PW * (Λ * Λ)).trace) := by
    rw [hX1def, hY1def, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← conjM_mul,
      trace_conjM]
    congr 1
    · rw [Matrix.mul_assoc (PV * (Λ * Λ)) PV PV, projMat_idem, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, projMat_idem]
    · congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projMat_idem, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, projMat_idem]
  have htrpos : ∀ U : Submodule ℂ (EuclideanSpace ℂ d), 0 ≤ (projMat U * (Λ * Λ)).trace := by
    intro U
    have h1 : (projMat U * (Λ * Λ)).trace = ((Λ * projMat U)ᴴ * (Λ * projMat U)).trace := by
      rw [Matrix.conjTranspose_mul, projMat_herm, hΛh,
        show projMat U * Λ * (Λ * projMat U) = (projMat U * (Λ * Λ)) * projMat U by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (projMat U * (Λ * Λ)) (projMat U),
        ← Matrix.mul_assoc (projMat U) (projMat U), projMat_idem]
    rw [h1]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have ha := htrpos V
  have hb := htrpos W
  have hab : (PV * (Λ * Λ)).trace.re + (PW * (Λ * Λ)).trace.re ≤ 1 := by
    have hR : (1 - PV - PW).PosSemidef := by
      have hPVi : PV * PV = PV := projMat_idem V
      have hPWi : PW * PW = PW := projMat_idem W
      have hidem : (1 - PV - PW) * (1 - PV - PW) = 1 - PV - PW := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPVi, hPWi,
          hVW0, hWV0]
        abel
      have hherm : (1 - PV - PW)ᴴ = 1 - PV - PW := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          projMat_herm, projMat_herm]
      have h3 : 1 - PV - PW = (1 - PV - PW)ᴴ * (1 - PV - PW) := by rw [hherm, hidem]
      rw [h3]
      exact posSemidef_conjTranspose_mul_self _
    have hΛΛ : (Λ * Λ).PosSemidef := by
      rw [show Λ * Λ = Λᴴ * Λ by rw [hΛh]]
      exact posSemidef_conjTranspose_mul_self _
    have := trace_mul_psd _ _ hR hΛΛ
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, trace_self_mul Λ hΛh, hΛF] at this
    linarith
  have ha' := Complex.nonneg_iff.mp ha
  have hb' := Complex.nonneg_iff.mp hb
  have hfin : (X1 * Y1).trace.re = (PV * (Λ * Λ)).trace.re * (PW * (Λ * Λ)).trace.re := by
    rw [hX1Y1, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← ha'.2, ← hb'.2]
    ring
  rw [hmass, htr1]
  calc (Q * Y1).trace.re ≤ (X1 * Y1).trace.re := hineq
    _ = (PV * (Λ * Λ)).trace.re * (PW * (Λ * Λ)).trace.re := hfin
    _ ≤ 1 / 4 := by nlinarith [sq_nonneg ((PV * (Λ * Λ)).trace.re - (PW * (Λ * Λ)).trace.re)]
