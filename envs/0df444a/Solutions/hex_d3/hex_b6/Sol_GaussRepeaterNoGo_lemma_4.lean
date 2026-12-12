-- Prove2me | solution 1 for GaussRepeaterNoGo.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T11:26:10.052587+00:00
-- url     : https://prove2.me/submissions/dc2e7ab4-c17d-476d-8a9e-51cf3807f3c2

import Mathlib
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_e8.hex_a2.Def_GaussRepeaterNoGo_GaussOpQCM

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo

private theorem repeater_cplx_mul {m n o : Type} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

end GaussRepeaterNoGo

open scoped Matrix MatrixOrder ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic Omega)

namespace GaussRepeaterNoGo

private theorem repeater_dsum_mul {K : Type} [Semiring K] {A B : Type} [Fintype A] [Fintype B]
    (P Q : Matrix (A × Fin 2) (A × Fin 2) K) (R S : Matrix (B × Fin 2) (B × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P*Q) (R*S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem repeater_dsum_transpose {K : Type} [Zero K] {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) K) (Q : Matrix (B × Fin 2) (B × Fin 2) K) :
    (dsum P Q).transpose = dsum P.transpose Q.transpose := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> rfl

private theorem repeater_dsum_one {K : Type} [Zero K] [One K] {A B : Type}
    [DecidableEq A] [DecidableEq B] :
    dsum (1 : Matrix (A × Fin 2) (A × Fin 2) K) (1 : Matrix (B × Fin 2) (B × Fin 2) K) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, Matrix.one_apply, Prod.ext_iff]

private theorem repeater_omega_dsum {A B : Type} [DecidableEq A] [DecidableEq B] :
    Omega (A ⊕ B) = dsum (Omega A) (Omega B) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Omega, dsum]

private theorem repeater_omega_skew {B : Type} [DecidableEq B] :
    (Omega B).transpose = -Omega B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    by_cases h : i = j <;> simp [Omega, h, eq_comm]

private theorem repeater_omega_sq {B : Type} [Fintype B] [DecidableEq B] :
    Omega B * Omega B = -1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Omega, Matrix.one_apply, Prod.ext_iff,
      ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> split_ifs <;> simp_all

private theorem repeater_posValid {I : Type} [Fintype I] [DecidableEq I]
    (V : OscillatorCovariance I) (hV : (cplx V - Complex.I • cplx (Omega I)).PosSemidef) :
    IsValidCov V := by
  have hHerm := hV.isHermitian
  have hVt : V.transpose = V := by
    ext i j
    have h := congrArg (fun M : Matrix (I × Fin 2) (I × Fin 2) ℂ => (M i j).re) hHerm
    simpa [Matrix.conjTranspose_apply, Complex.star_def, repeater_cplx_apply, Complex.mul_re] using h
  refine ⟨hVt, ?_⟩
  have h := hV.transpose
  have he : (cplx V - Complex.I • cplx (Omega I)).transpose =
      cplx V + Complex.I • cplx (Omega I) := by
    ext i j
    have h1 := congrArg (fun T : OscillatorCovariance I => T i j) hVt
    have h2 := congrArg (fun T : OscillatorCovariance I => T i j) (repeater_omega_skew (B := I))
    change V j i = V i j at h1
    change Omega I j i = -Omega I i j at h2
    simp [repeater_cplx_apply, h1, h2]
  rw [he] at h
  exact h

private theorem repeater_cplx_neg {m n : Type} (V : Matrix m n ℝ) :
    cplx (-V) = -cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_transpose {m n : Type} (V : Matrix m n ℝ) :
    cplx V.transpose = (cplx V)ᴴ := by
  ext i j
  simp [repeater_cplx_apply, Matrix.conjTranspose_apply, Complex.star_def]

private theorem repeater_cplx_one {m : Type} [DecidableEq m] :
    cplx (1 : Matrix m m ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [repeater_cplx_apply, Matrix.one_apply, h]

private theorem repeater_cplx_dsum {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) ℝ) (Q : Matrix (B × Fin 2) (B × Fin 2) ℝ) :
    cplx (dsum P Q) = dsum (cplx P) (cplx Q) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, repeater_cplx_apply]

private theorem repeater_cplx_scale {m n : Type} (c : ℝ) (V : Matrix m n ℝ) :
    cplx (c • V) = (c : ℂ) • cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_sub {m n : Type} (P Q : Matrix m n ℝ) :
    cplx (P-Q) = cplx P - cplx Q := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_dsum_pos {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Q : Matrix (B × Fin 2) (B × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) Q).PosSemidef := by
  let J : Matrix ((A ⊕ B) × Fin 2) (B × Fin 2) ℂ := fun i j =>
    match i.1 with
    | .inl _ => 0
    | .inr b => (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) (b,i.2) j
  have hin (i : (A ⊕ B) × Fin 2) (j : B × Fin 2) :
      (J * Q) i j = match i.1 with | .inl _ => 0 | .inr b => Q (b,i.2) j := by
    obtain ⟨i,k⟩ := i
    rw [Matrix.mul_apply]
    rcases i <;> simp [J, Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h := hQ.mul_mul_conjTranspose_same J
  convert h using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  simp only [hin, Matrix.conjTranspose_apply]
  rcases i <;> rcases j <;>
    simp [J, dsum, Matrix.one_apply, mul_ite, apply_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

end GaussRepeaterNoGo

set_option maxHeartbeats 1200000
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (Omega IsValidCov)

namespace GaussRepeaterNoGo

private theorem blockMul {K : Type} [Semiring K] {A B C D E F : Type}
    [Fintype B] [Fintype E]
    (P : Matrix (A × Fin 2) (B × Fin 2) K) (Q : Matrix (B × Fin 2) (C × Fin 2) K)
    (R : Matrix (D × Fin 2) (E × Fin 2) K) (S : Matrix (E × Fin 2) (F × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P * Q) (R * S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem blockStar {A B C D : Type}
    (P : Matrix (A × Fin 2) (B × Fin 2) ℂ) (R : Matrix (C × Fin 2) (D × Fin 2) ℂ) :
    (dsum P R)ᴴ = dsum Pᴴ Rᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Matrix.conjTranspose_apply, dsum]

private theorem complexBlock {A B C D : Type}
    (P : Matrix (A × Fin 2) (B × Fin 2) ℝ) (R : Matrix (C × Fin 2) (D × Fin 2) ℝ) :
    cplx (dsum P R) = dsum (cplx P) (cplx R) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, repeater_cplx_apply]

private theorem complexAdd {r s : Type} (A B : Matrix r s ℝ) :
    cplx (A + B) = cplx A + cplx B := by
  ext i j
  simp [repeater_cplx_apply]

private theorem channelPreservesExtendibility
    {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (W : OscillatorCovariance (A ⊕ B))
    (g : ℝ) (hW : FracExt W g) (X : Matrix (C × Fin 2) (B × Fin 2) ℝ)
    (Y : OscillatorCovariance C) (hchan : IsPhysicalChannel X Y) :
    FracExt (channelQCM X Y W) g := by
  obtain ⟨hg0, hg1, Δ, hΔ, h⟩ := hW
  obtain ⟨hY, hnoise⟩ := hchan
  let x := cplx X
  let q := cplx (X * Omega B * X.transpose)
  let E := X * Δ * X.transpose + Y
  have hxq : q = x * cplx (Omega B) * xᴴ := by
    simp only [q, x, repeater_cplx_mul, repeater_cplx_transpose]
  have hE : cplx E = x * cplx Δ * xᴴ + cplx Y := by
    simp only [E, x, complexAdd, repeater_cplx_mul, repeater_cplx_transpose]
  have hD : IsValidCov E := by
    refine ⟨by simp [E, transpose_mul, Matrix.mul_assoc, hΔ.1, hY], ?_⟩
    change (cplx E + Complex.I • cplx (Omega C)).PosSemidef
    have ht : cplx E + Complex.I • cplx (Omega C) =
        x * (cplx Δ + Complex.I • cplx (Omega B)) * xᴴ +
          (cplx Y + Complex.I • cplx (Omega C) - Complex.I • q) := by
      rw [hE, hxq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [ht]
    exact (hΔ.2.mul_mul_conjTranspose_same x).add hnoise
  refine ⟨hg0, hg1, E, hD, ?_⟩
  have hXt : (X * Omega B * X.transpose).transpose = -(X * Omega B * X.transpose) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      repeater_omega_skew, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have ht : (cplx Y + Complex.I • cplx (Omega C) - Complex.I • q).transpose =
      cplx Y - Complex.I • cplx (Omega C) + Complex.I • q := by
    ext i j
    have a := congrFun (congrFun hY i) j
    have b := congrFun (congrFun (repeater_omega_skew (B := C)) i) j
    have c := congrFun (congrFun hXt i) j
    change Y j i = Y i j at a
    change Omega C j i = -Omega C i j at b
    change (X * Omega B * X.transpose) j i = -(X * Omega B * X.transpose) i j at c
    simp [q, a, b, c, repeater_cplx_apply, sub_eq_add_neg]
  have hminus := hnoise.transpose
  change (cplx Y + Complex.I • cplx (Omega C) - Complex.I • q).transpose.PosSemidef at hminus
  rw [ht] at hminus
  let P := dsum (1 : Matrix (A × Fin 2) (A × Fin 2) ℂ) x
  let T : Matrix ((A ⊕ B) × Fin 2) ((A ⊕ B) × Fin 2) ℂ :=
    dsum (Complex.I • cplx (Omega A))
      (((1 - g : ℝ) : ℂ) • cplx Δ + (Complex.I * (g : ℂ)) • cplx (Omega B))
  have hQ : (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ)
      ((g : ℂ) • (cplx Y - Complex.I • cplx (Omega C) + Complex.I • q))).PosSemidef := by
    apply repeater_dsum_pos
    convert hminus.smul hg0 using 1
    ext i j
    simp [Complex.real_smul, mul_add]
  have hcong :
      (P * (cplx W - T) * Pᴴ +
        dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ)
          ((g : ℂ) • (cplx Y - Complex.I • cplx (Omega C) + Complex.I • q))).PosSemidef :=
    (h.mul_mul_conjTranspose_same P).add hQ
  have hresult :
      P * (cplx W - T) * Pᴴ +
          dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ)
            ((g : ℂ) • (cplx Y - Complex.I • cplx (Omega C) + Complex.I • q)) =
        cplx (channelQCM X Y W) - dsum (Complex.I • cplx (Omega A))
          (((1 - g : ℝ) : ℂ) • cplx E + (Complex.I * (g : ℂ)) • cplx (Omega C)) := by
    have HP : cplx (channelQCM X Y W) =
        P * cplx W * Pᴴ + dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) (cplx Y) := by
      simp only [channelQCM, P, x, complexAdd, repeater_cplx_mul, repeater_cplx_transpose,
        complexBlock, repeater_cplx_one]
      rfl
    rw [HP, Matrix.mul_sub, Matrix.sub_mul]
    have HB :
        P * T * Pᴴ = dsum (Complex.I • cplx (Omega A))
          (((1 - g : ℝ) : ℂ) • (x * cplx Δ * xᴴ) + (Complex.I * (g : ℂ)) • q) := by
      simp only [P, T, blockStar, blockMul, one_mul, conjTranspose_one, mul_one,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hxq]
    rw [HB, hE]
    ext ⟨a,i⟩ ⟨b,j⟩
    rcases a <;> rcases b <;>
      simp [dsum, Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul] <;> ring
  exact hresult ▸ hcong

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem covMinus {B : Type} [Fintype B] [DecidableEq B] {V : OscillatorCovariance B}
    (h : IsValidCov V) : (cplx V - Complex.I • cplx (Omega B)).PosSemidef := by
  have h' : (cplx V + Complex.I • cplx (Omega B)).PosSemidef := h.2
  have ht : (cplx V + Complex.I • cplx (Omega B)).transpose =
      cplx V - Complex.I • cplx (Omega B) := by
    ext i j
    have ha := congrFun (congrFun h.1 i) j
    have hb := congrFun (congrFun (repeater_omega_skew (B := B)) i) j
    change V j i = V i j at ha
    change Omega B j i = -Omega B i j at hb
    simp [ha, hb, repeater_cplx_apply, sub_eq_add_neg]
  exact ht ▸ h'.transpose

private theorem covariancePositive {B : Type} [Fintype B] [DecidableEq B]
    {V : OscillatorCovariance B} (h : IsValidCov V) : (cplx V).PosDef := by
  let F := Complex.I • cplx (Omega B)
  have hp : (cplx V + F).PosSemidef := h.2
  have hm : (cplx V - F).PosSemidef := covMinus h
  have hsum : (cplx V + F) + (cplx V - F) = (2 : ℝ) • cplx V := by
    rw [two_smul]
    abel
  have hh := hp.add hm
  rw [hsum] at hh
  have hv := hh.smul (show 0 ≤ (1/2 : ℝ) by norm_num)
  rw [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at hv
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hv.1
  intro x hx
  apply lt_of_le_of_ne ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hv).2 x)
  intro hzero
  have he : (star x ⬝ᵥ (cplx V + F) *ᵥ x) + (star x ⬝ᵥ (cplx V - F) *ᵥ x) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.smul_mulVec, dotProduct_smul,
      ← hzero, smul_zero]
  have ha := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 x
  have hb := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm).2 x
  have h0a : star x ⬝ᵥ (cplx V + F) *ᵥ x = 0 :=
    le_antisymm (he ▸ le_add_of_nonneg_right hb) ha
  have h0b : star x ⬝ᵥ (cplx V - F) *ᵥ x = 0 := by simpa [h0a] using he
  have hxp := (hp.dotProduct_mulVec_zero_iff x).mp h0a
  have hxm := (hm.dotProduct_mulVec_zero_iff x).mp h0b
  have hfx : F *ᵥ x = 0 := by
    have hh := congrArg₂ Sub.sub hxp hxm
    change (cplx V + F) *ᵥ x - (cplx V - F) *ᵥ x = 0 - 0 at hh
    rw [← Matrix.sub_mulVec, show cplx V + F - (cplx V - F) = F + F by abel,
      Matrix.add_mulVec, sub_zero, ← two_smul ℂ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hω : cplx (Omega B) *ᵥ x = 0 := by
    change (Complex.I • cplx (Omega B)) *ᵥ x = 0 at hfx
    rw [Matrix.smul_mulVec] at hfx
    exact (smul_eq_zero.mp hfx).resolve_left Complex.I_ne_zero
  have hsq : cplx (Omega B) * cplx (Omega B) = -1 := by
    rw [← repeater_cplx_mul, repeater_omega_sq, repeater_cplx_neg, repeater_cplx_one]
  have hh := congrArg (fun y => cplx (Omega B) *ᵥ y) hω
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec,
    neg_eq_zero] at hh
  exact hx hh

private theorem schurLower {U D : Type} [Fintype U] [Fintype D] [DecidableEq D]
    (P Q : Matrix U U ℂ) (C E : Matrix U D ℂ) (B F : Matrix D D ℂ)
    (hB : B.PosDef) (hF : F.PosDef) (t : ℝ) (ht : 0 ≤ t)
    (h : (fromBlocks P C Cᴴ B - t • fromBlocks Q E Eᴴ F).PosSemidef) :
    ((P - C * B⁻¹ * Cᴴ) - t • (Q - E * F⁻¹ * Eᴴ)).PosSemidef := by
  letI := hB.isUnit.invertible
  letI := hF.isUnit.invertible
  have h0 : (fromBlocks (E * F⁻¹ * Eᴴ) E Eᴴ F).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ _ _ hF).mpr (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  rw [show P - C * B⁻¹ * Cᴴ - t • (Q - E * F⁻¹ * Eᴴ) =
    P - t • (Q - E * F⁻¹ * Eᴴ) - C * B⁻¹ * Cᴴ by abel]
  apply (Matrix.PosDef.fromBlocks₂₂ _ _ hB).mp
  have he : fromBlocks (P - t • (Q - E * F⁻¹ * Eᴴ)) C Cᴴ B =
      (fromBlocks P C Cᴴ B - t • fromBlocks Q E Eᴴ F) +
        t • fromBlocks (E * F⁻¹ * Eᴴ) E Eᴴ F := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Complex.real_smul] <;> ring
  exact he.symm ▸ h.add (h0.smul ht)

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private def sliceWithPivot {K S : Type} (f : K → S) (z : S) : K ⊕ Unit → S :=
  Sum.elim f (fun _ => z)

private def scalarBlock (d : ℝ) : Matrix Unit Unit ℂ := fun _ _ => (d : ℂ)

private def pivotCol {K S : Type} (V : Matrix S S ℝ) (f : K → S) (z : S) :
    Matrix K Unit ℂ := fun i _ => (V (f i) z : ℂ)

private noncomputable def conditioned {K S : Type} (V : Matrix S S ℝ) (f : K → S) (z : S) :
    Matrix K K ℝ := fun i j => V (f i) (f j) - V (f i) z * V z (f j) / V z z

private theorem scalarBlock_pos {a : ℝ} (h : 0 < a) : (scalarBlock a).PosDef := by
  have hh : 0 < (a : ℂ) := (RCLike.ofReal_pos (K := ℂ)).mpr h
  convert Matrix.PosDef.diagonal (fun _ : Unit => hh) using 1
  ext ⟨⟩ ⟨⟩
  simp [scalarBlock]

private theorem sliceBlocks {K S : Type} (V : Matrix S S ℝ) (hV : V.transpose = V)
    (f : K → S) (z : S) :
    (cplx V).submatrix (sliceWithPivot f z) (sliceWithPivot f z) =
      fromBlocks (cplx (V.submatrix f f)) (pivotCol V f z) (pivotCol V f z)ᴴ
        (scalarBlock (V z z)) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · have h := congrFun (congrFun hV (f j)) z
    change V z (f j) = V (f j) z at h
    simp [Matrix.submatrix_apply, sliceWithPivot, pivotCol, Matrix.fromBlocks,
      Matrix.conjTranspose_apply, repeater_cplx_apply, h, Complex.star_def]
  · rfl

private theorem pivotCorrection {K S : Type} (V : Matrix S S ℝ) (hV : V.transpose = V)
    (f : K → S) (z : S) :
    cplx (V.submatrix f f) -
      pivotCol V f z * (scalarBlock (V z z))⁻¹ * (pivotCol V f z)ᴴ =
      cplx (conditioned V f z) := by
  ext i j
  have h := congrFun (congrFun hV (f j)) z
  change V z (f j) = V (f j) z at h
  simp [Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply, pivotCol, scalarBlock,
    repeater_cplx_apply, conditioned, h, Ring.inverse_eq_inv, Matrix.conjTranspose_apply,
    Complex.star_def, div_eq_mul_inv]
  ring

private theorem conditionedTranspose {K S : Type}
    (V : Matrix S S ℝ) (hV : V.transpose = V) (f : K → S) (z : S) :
    (conditioned V f z).transpose = conditioned V f z := by
  ext i j
  have h (p q : S) : V p q = V q p := (congrFun (congrFun hV q) p)
  change V (f j) (f i) - V (f j) z * V z (f i) / V z z = _
  rw [h (f j) (f i), h (f j) z, h z (f i), mul_comm]
  rfl

private theorem fracValid {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (g : ℝ) (h : FracExt V g) : IsValidCov V := by
  obtain ⟨hg0, hg1, Δ, hΔ, hp⟩ := h
  apply repeater_posValid
  have h0 := repeater_dsum_pos (A := A) _ (covMinus hΔ)
  have hR := hp.add (h0.smul (sub_nonneg.mpr hg1))
  convert hR using 1
  rw [repeater_omega_dsum, complexBlock]
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;>
    simp [dsum, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] <;> ring

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem homodynePreservesExtendibility
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (W : OscillatorCovariance (A ⊕ B)) (g : ℝ) (hW : FracExt W g) (b₀ : B) :
    FracExt (homodyneQCM b₀ W) g := by
  classical
  let R := {b : B // b ≠ b₀}
  let f : R × Fin 2 → B × Fin 2 := fun u => (u.1.val, u.2)
  let p : (A ⊕ R) × Fin 2 → (A ⊕ B) × Fin 2 := fun u => (Sum.map id Subtype.val u.1, u.2)
  let x : B × Fin 2 := (b₀, 0)
  let y : (A ⊕ B) × Fin 2 := (Sum.inr b₀, 0)
  have hV := fracValid W g hW
  obtain ⟨hg0, hg1, Δ, hΔ, hh⟩ := hW
  have wpos : (scalarBlock (W y y)).PosDef := by
    apply scalarBlock_pos
    have hd := (covariancePositive hV).diag_pos (i := y)
    exact (RCLike.ofReal_pos (K := ℂ)).mp hd
  have dpos : (scalarBlock (Δ x x)).PosDef := by
    apply scalarBlock_pos
    have hd := (covariancePositive hΔ).diag_pos (i := x)
    exact (RCLike.ofReal_pos (K := ℂ)).mp hd
  let δ := conditioned Δ f x
  have Δshift : (Complex.I • cplx (Omega B)).submatrix (sliceWithPivot f x) (sliceWithPivot f x) =
      fromBlocks (Complex.I • cplx (Omega R)) 0 0 (0 : Matrix Unit Unit ℂ) := by
    ext (a | a) (b | b)
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      simp [sliceWithPivot, f, Matrix.fromBlocks, Omega, repeater_cplx_apply, Subtype.coe_inj]
    · rcases a with ⟨a,i⟩
      simp [sliceWithPivot, f, x, Matrix.fromBlocks, Omega, repeater_cplx_apply, a.property]
    · rcases b with ⟨b,j⟩
      simp [sliceWithPivot, f, x, Matrix.fromBlocks, Omega, repeater_cplx_apply, Ne.symm b.property]
    · simp [sliceWithPivot, f, x, Matrix.fromBlocks, Omega, repeater_cplx_apply]
  have hδ : IsValidCov δ := by
    refine ⟨conditionedTranspose Δ hΔ.1 f x, ?_⟩
    letI := dpos.isUnit.invertible
    let S := sliceWithPivot f x
    have hpos := hΔ.2.submatrix S
    have he : (cplx Δ + Complex.I • cplx (Omega B)).submatrix S S =
        fromBlocks (cplx (Δ.submatrix f f) + Complex.I • cplx (Omega R))
          (pivotCol Δ f x) (pivotCol Δ f x)ᴴ (scalarBlock (Δ x x)) := by
      change ((cplx Δ).submatrix S S +
        (Complex.I • cplx (Omega B)).submatrix S S) = _
      rw [show (cplx Δ).submatrix S S = _ from sliceBlocks Δ hΔ.1 f x, show
        (Complex.I • cplx (Omega B)).submatrix S S = _ from Δshift,
        Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
    change (cplx Δ + Complex.I • cplx (Omega B)).submatrix S S |>.PosSemidef at hpos
    rw [he] at hpos
    have h' := (Matrix.PosDef.fromBlocks₂₂ _ _ dpos).mp hpos
    change (cplx δ + Complex.I • cplx (Omega R)).PosSemidef
    rw [← pivotCorrection Δ hΔ.1 f x]
    have horder :
        cplx (Δ.submatrix f f) - pivotCol Δ f x * (scalarBlock (Δ x x))⁻¹ *
          (pivotCol Δ f x)ᴴ + Complex.I • cplx (Omega R) =
        cplx (Δ.submatrix f f) + Complex.I • cplx (Omega R) -
          pivotCol Δ f x * (scalarBlock (Δ x x))⁻¹ * (pivotCol Δ f x)ᴴ := by abel
    exact horder.symm ▸ h' 
  refine ⟨hg0, hg1, δ, hδ, ?_⟩
  let T : OscillatorCovariance (A ⊕ B) := dsum 0 Δ
  let K := dsum (Complex.I • cplx (Omega A)) ((Complex.I * (g : ℂ)) • cplx (Omega B))
  let K' := dsum (Complex.I • cplx (Omega A)) ((Complex.I * (g : ℂ)) • cplx (Omega R))
  let S := sliceWithPivot p y
  have hT : T.transpose = T := by
    dsimp [T]
    rw [repeater_dsum_transpose, transpose_zero, hΔ.1]
  have Wshift : K.submatrix S S = fromBlocks K' 0 0 (0 : Matrix Unit Unit ℂ) := by
    ext (a | a) (b | b)
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      rcases a <;> rcases b <;>
        simp [S, sliceWithPivot, p, K, K', Matrix.fromBlocks, dsum, Omega,
          repeater_cplx_apply, Subtype.coe_inj]
    · rcases a with ⟨a,i⟩
      rcases a with a | a
      · rfl
      · simp [S, sliceWithPivot, p, y, K, Matrix.fromBlocks, dsum, Omega, repeater_cplx_apply, a.property]
    · rcases b with ⟨b,j⟩
      rcases b with b | b
      · rfl
      · simp [S, sliceWithPivot, p, y, K, Matrix.fromBlocks, dsum, Omega, repeater_cplx_apply, Ne.symm b.property]
    · simp [S, sliceWithPivot, y, K, Matrix.fromBlocks, dsum, Omega, repeater_cplx_apply]
  have hh' : (cplx W - K - (1 - g) • cplx T).PosSemidef := by
    convert hh using 1
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i <;> rcases j <;>
      simp [T, K, dsum, repeater_cplx_apply, Complex.real_smul, Complex.ofReal_sub,
        Complex.ofReal_one] <;> ring
  have hblock : (cplx W - K).submatrix S S =
      fromBlocks (cplx (W.submatrix p p) - K') (pivotCol W p y) (pivotCol W p y)ᴴ
        (scalarBlock (W y y)) := by
    change (cplx W).submatrix S S - K.submatrix S S = _
    rw [show (cplx W).submatrix S S = _ from sliceBlocks W hV.1 p y, Wshift]
    ext (a | a) (b | b) <;> simp [Matrix.fromBlocks]
  have hsrc := hh'.submatrix S
  change ((cplx W - K).submatrix S S - (1 - g) • (cplx T).submatrix S S).PosSemidef at hsrc
  rw [hblock, show (cplx T).submatrix S S = _ from sliceBlocks T hT p y] at hsrc
  have hSchur := schurLower _ _ _ _ _ _ wpos (show (scalarBlock (T y y)).PosDef from dpos)
    (1 - g) (sub_nonneg.mpr hg1) hsrc
  have hStep : (cplx (conditioned W p y) - K' - (1 - g) • cplx (conditioned T p y)).PosSemidef := by
    rw [← pivotCorrection W hV.1 p y, ← pivotCorrection T hT p y]
    convert hSchur using 1 <;> abel
  have hTcond : conditioned T p y = dsum (0 : OscillatorCovariance A) δ := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i <;> rcases j <;> simp [conditioned, T, p, y, dsum, δ, f, x]
  change (cplx (conditioned W p y) - _).PosSemidef
  rw [hTcond, complexBlock] at hStep
  convert hStep using 1
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;>
    simp [K', dsum, repeater_cplx_apply, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_one] <;> ring

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

open GaussEITomo (zflip)

private def liftOption {I J : Type} (f : I → Option J) (N : Matrix J J ℂ) : Matrix I I ℂ :=
  fun i j => match f i, f j with | some a, some b => N a b | _, _ => 0

private theorem liftOption_pos {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → Option J) {N : Matrix J J ℂ} (hN : N.PosSemidef) :
    (liftOption f N).PosSemidef := by
  let S : Matrix I J ℂ := fun i j => if f i = some j then 1 else 0
  have h := hN.mul_mul_conjTranspose_same S
  have hSN (i : I) (j : J) : (S * N) i j =
      match f i with | none => 0 | some a => N a j := by
    rw [Matrix.mul_apply]
    cases e : f i <;> simp [S, e, ite_mul, Finset.sum_ite_eq]
  convert h using 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  cases hi : f i <;> cases hj : f j <;>
    simp [liftOption, hi, hj, hSN, S, Matrix.conjTranspose_apply, apply_ite, mul_ite, Finset.sum_ite_eq]

private theorem cplx_invData {I : Type} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ)
    (ht : D.transpose = D) (h : (cplx D).PosDef) :
    pinvSym D = D⁻¹ ∧ cplx D⁻¹ = (cplx D)⁻¹ ∧ (D⁻¹).transpose = D⁻¹ := by
  have hc := (Matrix.isUnit_iff_isUnit_det (cplx D)).mp h.isUnit
  have hdet : IsUnit D.det := by
    change IsUnit ((Complex.ofRealHom.mapMatrix D).det) at hc
    rw [← Complex.ofRealHom.map_det] at hc
    rw [isUnit_iff_ne_zero] at hc ⊢
    exact fun h₀ => hc (by simp [h₀])
  have hu := (Matrix.isUnit_iff_isUnit_det D).mpr hdet
  have hp : pinvSym D = D⁻¹ := by
    unfold pinvSym
    rw [cfc_ringInverse_id D hu (show IsSelfAdjoint D from ht)]
    letI := hu.invertible
    rw [Ring.inverse_invertible, Matrix.invOf_eq_nonsing_inv]
  refine ⟨hp, ?_, by rw [Matrix.transpose_nonsing_inv, ht]⟩
  symm
  apply Matrix.inv_eq_right_inv
  rw [← repeater_cplx_mul, Matrix.mul_nonsing_inv _ hdet, repeater_cplx_one]

private theorem zflipTranspose {B : Type} [DecidableEq B] : (zflip B).transpose = zflip B := by
  exact Matrix.diagonal_transpose _

private theorem zflipOmega {B : Type} [Fintype B] [DecidableEq B] :
    zflip B * Omega B * zflip B = -Omega B := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
    simp [zflip, Omega, Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    split_ifs <;> simp_all

private theorem choiTildeCertificates {B C : Type}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (Γ : OscillatorCovariance (B ⊕ C)) (hΓ : IsValidCov Γ) :
    (choiTilde Γ).transpose = choiTilde Γ ∧
    (cplx (choiTilde Γ)).PosSemidef ∧
    (cplx (choiTilde Γ) - dsum (-(Complex.I • cplx (Omega B)))
      (Complex.I • cplx (Omega C))).PosSemidef := by
  let L := dsum (zflip B) (1 : OscillatorCovariance C)
  have hL : L.transpose = L := by rw [repeater_dsum_transpose, zflipTranspose, transpose_one]
  have hLt : (cplx L)ᴴ = cplx L := by rw [← repeater_cplx_transpose, hL]
  refine ⟨?_, ?_, ?_⟩
  · change (L * Γ * L).transpose = L * Γ * L
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hΓ.1, hL]
  · change (cplx (L * Γ * L)).PosSemidef
    rw [repeater_cplx_mul, repeater_cplx_mul]
    have h := (covariancePositive hΓ).posSemidef.mul_mul_conjTranspose_same (cplx L)
    rwa [hLt] at h
  · have h := (covMinus hΓ).mul_mul_conjTranspose_same (cplx L)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hLt] at h
    rw [← repeater_cplx_mul, ← repeater_cplx_mul, ← repeater_cplx_mul, ← repeater_cplx_mul] at h
    change (cplx (L * Γ * L) - Complex.I • cplx (L * Omega (B ⊕ C) * L)).PosSemidef at h
    rw [repeater_omega_dsum, blockMul, blockMul, zflipOmega, one_mul, mul_one, complexBlock,
      repeater_cplx_neg] at h
    convert h using 1
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i <;> rcases j <;> simp [choiTilde, L, dsum]

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem choiPreservesExtendibility
    {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (W : OscillatorCovariance (A ⊕ B))
    (g : ℝ) (hW : FracExt W g) (Γ : OscillatorCovariance (B ⊕ C)) (hΓ : IsValidCov Γ) :
    FracExt (choiQCM Γ W) g := by
  classical
  let K := (A ⊕ C) × Fin 2
  let QB := B × Fin 2
  let QC := C × Fin 2
  let G := choiTilde Γ
  let inA (q : A × Fin 2) : (A ⊕ B) × Fin 2 := (Sum.inl q.1, q.2)
  let inB (q : QB) : (A ⊕ B) × Fin 2 := (Sum.inr q.1, q.2)
  let bG (q : QB) : (B ⊕ C) × Fin 2 := (Sum.inl q.1, q.2)
  let cG (q : QC) : (B ⊕ C) × Fin 2 := (Sum.inr q.1, q.2)
  let Wb := W.submatrix inB inB
  let Gb := G.submatrix bG bG
  let Gc := G.submatrix cG cG
  let Gcb := G.submatrix cG bG
  let D := Wb + Gb
  let P := dsum (W.submatrix inA inA) Gc
  let E : Matrix K QB ℝ := fun a b =>
    match a.1 with | .inl i => W (Sum.inl i,a.2) (inB b) | .inr j => Gcb (j,a.2) b
  let F : Matrix K QB ℝ := fun a b =>
    match a.1 with | .inl _ => 0 | .inr j => Gcb (j,a.2) b
  have evalEL (a : A) (i : Fin 2) (b : QB) :
      cplx E (Sum.inl a,i) b = (W (Sum.inl a,i) (inB b) : ℂ) := rfl
  have evalER (a : C) (i : Fin 2) (b : QB) :
      cplx E (Sum.inr a,i) b = (Gcb (a,i) b : ℂ) := rfl
  have evalFL (a : A) (i : Fin 2) (b : QB) :
      cplx F (Sum.inl a,i) b = 0 := Complex.ofReal_zero
  have evalFR (a : C) (i : Fin 2) (b : QB) :
      cplx F (Sum.inr a,i) b = (Gcb (a,i) b : ℂ) := rfl
  have hWV := fracValid W g hW
  obtain ⟨hg0, hg1, Δ, hΔ, h0⟩ := hW
  obtain ⟨hGt, hG, hg⟩ := choiTildeCertificates Γ hΓ
  let J := Δ + Gb
  have htGb : Gb.transpose = Gb := by dsimp [Gb]; rw [Matrix.transpose_submatrix, hGt]
  have htWb : Wb.transpose = Wb := by dsimp [Wb]; rw [Matrix.transpose_submatrix, hWV.1]
  have htD : D.transpose = D := by simp [D, htGb, htWb]
  have htJ : J.transpose = J := by simp [J, htGb, hΔ.1]
  have hGb : (cplx Gb).PosSemidef := hG.submatrix bG
  have hWb : (cplx Wb).PosDef :=
    (covariancePositive hWV).submatrix (by
      intro a b he
      exact Prod.ext (Sum.inr.inj (congrArg Prod.fst he)) (congrArg (fun q : (A ⊕ B) × Fin 2 => q.2) he))
  have hD : (cplx D).PosDef := by rw [show D = Wb + Gb from rfl, complexAdd]; exact hWb.add_posSemidef hGb
  have hJ : (cplx J).PosDef := by rw [show J = Δ + Gb from rfl, complexAdd]; exact (covariancePositive hΔ).add_posSemidef hGb
  obtain ⟨hDi, hDc, _⟩ := cplx_invData D htD hD
  obtain ⟨_, hJc, hJi⟩ := cplx_invData J htJ hJ
  let δ := Gc - Gcb * J⁻¹ * Gcb.transpose
  have hδ : IsValidCov δ := by
    apply repeater_posValid
    let r : QC ⊕ QB → (B ⊕ C) × Fin 2 := Sum.elim cG bG
    have HΔ : (dsum (cplx Δ - Complex.I • cplx (Omega B)) (0 : Matrix QC QC ℂ)).PosSemidef := by
      have ha := repeater_dsum_pos (A := C) _ (covMinus hΔ)
      have hh := ha.submatrix (fun a : (B ⊕ C) × Fin 2 => ((Equiv.sumComm B C) a.1,a.2))
      convert hh using 1
      ext ⟨a,i⟩ ⟨b,j⟩
      rcases a <;> rcases b <;> rfl
    have hpre := (hg.add HΔ).submatrix r
    have he :
        ((cplx G - dsum (-(Complex.I • cplx (Omega B))) (Complex.I • cplx (Omega C))) +
          dsum (cplx Δ - Complex.I • cplx (Omega B)) (0 : Matrix QC QC ℂ)).submatrix r r =
        fromBlocks (cplx Gc - Complex.I • cplx (Omega C)) (cplx Gcb) (cplx Gcb)ᴴ (cplx J) := by
      ext (a | a) (b | b)
      · rcases a with ⟨a,i⟩
        rcases b with ⟨b,j⟩
        simp [r, cG, Matrix.fromBlocks, dsum, Gc, repeater_cplx_apply]
      · rcases a with ⟨a,i⟩
        rcases b with ⟨b,j⟩
        simp [r, cG, bG, Matrix.fromBlocks, dsum, Gcb, repeater_cplx_apply]
      · have he := congrFun (congrFun hGt (cG b)) (bG a)
        change G (bG a) (cG b) = G (cG b) (bG a) at he
        simp [r, Matrix.fromBlocks, cG, bG, dsum, Gcb, repeater_cplx_apply, Matrix.conjTranspose_apply] at he ⊢
        rw [he]
      · rcases a with ⟨a,i⟩
        rcases b with ⟨b,j⟩
        simp [r, bG, Matrix.fromBlocks, dsum, J, Gb, repeater_cplx_apply]
        ring
    change _ at hpre
    rw [he] at hpre
    letI := hJ.isUnit.invertible
    have hh := (Matrix.PosDef.fromBlocks₂₂ _ _ hJ).mp hpre
    rw [show cplx δ = cplx Gc - cplx Gcb * (cplx J)⁻¹ * (cplx Gcb)ᴴ by
      simp only [δ, repeater_cplx_sub, repeater_cplx_mul, hJc, repeater_cplx_transpose]]
    have horder : cplx Gc - cplx Gcb * (cplx J)⁻¹ * (cplx Gcb)ᴴ -
        Complex.I • cplx (Omega C) = cplx Gc - Complex.I • cplx (Omega C) -
          cplx Gcb * (cplx J)⁻¹ * (cplx Gcb)ᴴ := by abel
    exact horder.symm ▸ hh
  refine ⟨hg0, hg1, δ, hδ, ?_⟩
  let O := K ⊕ QB
  let p : O → Option ((A ⊕ B) × Fin 2) := Sum.elim
    (fun i => match i.1 with | .inl a => some (Sum.inl a,i.2) | .inr _ => none)
    (fun i => some (inB i))
  let q : O → Option ((B ⊕ C) × Fin 2) := Sum.elim
    (fun i => match i.1 with | .inl _ => none | .inr c => some (Sum.inr c,i.2))
    (fun i => some (bG i))
  let N := dsum (Complex.I • cplx (Omega A)) ((Complex.I * (g : ℂ)) • cplx (Omega C))
  let P0 := cplx P - N
  let Q0 : Matrix K K ℂ := dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) (cplx Gc)
  have hP := liftOption_pos p h0
  have hQ := liftOption_pos q hg
  have hpq : (fromBlocks P0 (cplx E) (cplx E)ᴴ (cplx D) -
      (1 - g) • fromBlocks Q0 (cplx F) (cplx F)ᴴ (cplx J)).PosSemidef := by
    convert hP.add (hQ.smul hg0) using 1
    have symW (i j : (A ⊕ B) × Fin 2) : W j i = W i j := congrFun (congrFun hWV.1 i) j
    have symG (i j : (B ⊕ C) × Fin 2) : G j i = G i j := congrFun (congrFun hGt i) j
    ext (a | a) (b | b)
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      rcases a <;> rcases b <;>
        simp [Matrix.fromBlocks, P0, Q0, P, N, Gc, p, q, dsum, liftOption, cG, inA, G,
          repeater_cplx_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] <;> ring
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      rcases a <;>
        simp [Matrix.fromBlocks, evalEL, evalER, evalFL, evalFR, Gcb, p, q, dsum, liftOption, bG, cG, inB, G,
          repeater_cplx_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] <;> ring
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      rcases b <;>
        simp [Matrix.fromBlocks, evalEL, evalER, evalFL, evalFR, Gcb, p, q, dsum, liftOption, bG, cG, inB, G,
          repeater_cplx_apply, Matrix.conjTranspose_apply, symW, symG, Complex.real_smul,
          Complex.ofReal_sub, Complex.ofReal_one] <;> ring
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      simp [Matrix.fromBlocks, D, J, Wb, Gb, p, q, dsum, liftOption, bG, inB, G, cplx, Matrix.map_apply,
        repeater_cplx_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  have hS := schurLower _ _ _ _ _ _ hD hJ (1 - g) (sub_nonneg.mpr hg1) hpq
  have hF :
      cplx F * (cplx J)⁻¹ * (cplx F)ᴴ =
      dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ)
        (cplx Gcb * (cplx J)⁻¹ * (cplx Gcb)ᴴ) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rcases a <;> rcases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, evalFL, evalFR, dsum, repeater_cplx_apply]
  have hQschur : Q0 - cplx F * (cplx J)⁻¹ * (cplx F)ᴴ =
      dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) (cplx δ) := by
    rw [hF, show cplx δ = cplx Gc - cplx Gcb * (cplx J)⁻¹ * (cplx Gcb)ᴴ by
      simp only [δ, repeater_cplx_sub, repeater_cplx_mul, hJc, repeater_cplx_transpose]]
    ext ⟨a,i⟩ ⟨b,j⟩
    rcases a <;> rcases b <;> simp [Q0, dsum]
  have hEval : cplx (choiQCM Γ W) = cplx P - cplx E * (cplx D)⁻¹ * (cplx E)ᴴ := by
    have hForm : choiQCM Γ W = P - E * pinvSym D * E.transpose := by
      unfold choiQCM
      congr 2
      ext ⟨i,k⟩ ⟨j,l⟩
      rcases i <;> rcases j <;> rfl
    rw [hForm, hDi, repeater_cplx_sub, repeater_cplx_mul, repeater_cplx_mul, hDc, repeater_cplx_transpose]
  rw [hQschur] at hS
  rw [hEval]
  convert hS using 1
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;>
    simp [P0, N, dsum, Complex.ofReal_sub, Complex.ofReal_one, Complex.real_smul] <;> ring

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Lemma 4 (Monotonicity), p. 3, with the remark after it: fractional
extendibility is monotonic under Gaussian operations on `B`. If the QCM `V` on `A|B` is
`1/γ`-extendable and `W` on `A|B'` is the QCM after a Gaussian operation `G : B → B'` — any
finite composition of Gaussian channels `(X, Y)` (ancillas, Gaussian unitaries, partial traces),
homodyne measurements (for every outcome: the post-measurement QCM does not depend on it) and
Gaussian CP maps with a Choi QCM `Γ_{BB'}` (Schur-complement action, inverse on the support) —
then `W` is `1/γ`-extendable. -/
theorem _root_.solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (γ : ℝ) (hV : FracExt V γ)
    {B' : Type} [Fintype B'] [DecidableEq B'] (W : OscillatorCovariance (A ⊕ B'))
    (hW : GaussOpReach V B' W) :
    FracExt W γ := by
  induction hW with
  | refl => exact hV
  | channel X Y _ hChan ih =>
      exact channelPreservesExtendibility _ γ ih X Y hChan
  | homodyne b _ ih =>
      exact homodynePreservesExtendibility _ γ ih b
  | choi Γ _ hΓ ih =>
      exact choiPreservesExtendibility _ γ ih Γ hΓ


end GaussRepeaterNoGo
