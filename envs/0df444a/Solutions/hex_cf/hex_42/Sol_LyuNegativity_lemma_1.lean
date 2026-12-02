-- Prove2me | solution 1 for LyuNegativity.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T18:17:01.773318+00:00
-- url     : https://prove2.me/submissions/91cf2d74-4945-4694-bdec-32f912173989

import Mathlib
import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace LNP

open LyuNegativity


variable {a b : Type*}

/-- `P − P²` is positive semidefinite when `0 ≤ P ≤ I`. -/
theorem psd_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ)
    (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) : (P - P * P).PosSemidef := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ P := hP.nonneg
  set s := CFC.sqrt P with hs
  have hss : s * s = P := CFC.sqrt_mul_sqrt_self P h0
  have hsa : sᴴ = s := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  have key : sᴴ * (1 - P) * s = P - P * P := by
    rw [hsa, mul_sub, sub_mul, mul_one, hss, ← hss]; noncomm_ring
  rw [← key]
  exact hIP.conjTranspose_mul_mul_same s


theorem blk_mul [Fintype a] [Fintype b] (P Q : Matrix (a × b) (a × b) ℂ) (i j : a) :
    blk (P * Q) i j = ∑ k, blk P i k * blk Q k j := by
  ext x y
  simp only [blk, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blk_conjTranspose (P : Matrix (a × b) (a × b) ℂ) (i j : a) :
    blk Pᴴ i j = (blk P j i)ᴴ := by
  ext x y; simp [blk, conjTranspose_apply]

theorem blk_psd [Fintype b] (P : Matrix (a × b) (a × b) ℂ) (hP : P.PosSemidef) (l : a) :
    (blk P l l).PosSemidef := hP.submatrix (fun x => (l, x))

/-- Paper, proof of Lemma 1 (a), first bound: `∑_{k ≠ l} P_lk P_kl ≤ P_ll`. -/
theorem block_sum_le [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (P : Matrix (a × b) (a × b) ℂ) (hP : P.PosSemidef)
    (hIP : (1 - P).PosSemidef) (l : a) :
    (blk P l l - ∑ k ∈ univ.erase l, blk P l k * blk P k l).PosSemidef := by
  have h1 := blk_psd _ (psd_sub_sq P hP hIP) l
  have hdiag : blk (P - P * P) l l = blk P l l - blk P l l * blk P l l -
      ∑ k ∈ univ.erase l, blk P l k * blk P k l := by
    have : blk (P - P * P) l l = blk P l l - blk (P * P) l l := by ext x y; simp [blk]
    rw [this, blk_mul, ← Finset.add_sum_erase _ _ (mem_univ l)]; abel
  rw [hdiag] at h1
  have hsq : (blk P l l * blk P l l).PosSemidef := by
    have hH : (blk P l l)ᴴ = blk P l l := (blk_psd P hP l).isHermitian.eq
    simpa [hH] using posSemidef_conjTranspose_mul_self (blk P l l)
  have := h1.add hsq
  convert this using 1; abel

/-- Paper, proof of Lemma 1 (a), second bound: `P_lk P_kl ≤ I/4` for `k ≠ l`. -/
theorem block_term_le [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (P : Matrix (a × b) (a × b) ℂ) (hP : P.PosSemidef)
    (hIP : (1 - P).PosSemidef) (l k : a) (hkl : k ≠ l) :
    ((1 / 4 : ℂ) • (1 : Matrix b b ℂ) - blk P l k * blk P k l).PosSemidef := by
  have hH : Pᴴ = P := hP.isHermitian.eq
  have hterm : ∀ k', (blk P l k' * blk P k' l).PosSemidef := by
    intro k'
    have : blk P k' l = (blk P l k')ᴴ := by rw [← blk_conjTranspose, hH]
    rw [this]; exact posSemidef_self_mul_conjTranspose _
  have hdiag := psd_sub_sq P hP hIP
  have h1 := blk_psd _ hdiag l
  have hexp : blk (P - P * P) l l = blk P l l - blk P l l * blk P l l -
      ∑ k' ∈ univ.erase l, blk P l k' * blk P k' l := by
    have : blk (P - P * P) l l = blk P l l - blk (P * P) l l := by ext x y; simp [blk]
    rw [this, blk_mul, ← Finset.add_sum_erase _ _ (mem_univ l)]; abel
  rw [hexp] at h1
  have hrest : (∑ k' ∈ (univ.erase l).erase k, blk P l k' * blk P k' l).PosSemidef :=
    posSemidef_sum _ fun k' _ => hterm k'
  set D := blk P l l
  set X := blk P l k * blk P k l
  set R := ∑ k' ∈ (univ.erase l).erase k, blk P l k' * blk P k' l
  set c : Matrix b b ℂ := (1 / 2 : ℂ) • 1
  have hHD : Dᴴ = D := (blk_psd P hP l).isHermitian.eq
  have hcH : cᴴ = c := by simp [c, conjTranspose_smul]
  have hcen : ((D - c) * (D - c)).PosSemidef := by
    have : (D - c)ᴴ = D - c := by rw [conjTranspose_sub, hHD, hcH]
    simpa [this] using posSemidef_conjTranspose_mul_self (D - c)
  have hsplit : ∑ k' ∈ univ.erase l, blk P l k' * blk P k' l = X + R :=
    (Finset.add_sum_erase _ _ (mem_erase.2 ⟨hkl, mem_univ k⟩)).symm
  have hcc : c * c = (1 / 4 : ℂ) • 1 := by
    simp only [c, smul_mul_smul_comm, mul_one]; norm_num
  have hDc : D * c = c * D := by simp [c]
  have hident : (1 / 4 : ℂ) • (1 : Matrix b b ℂ) - X =
      (D - D * D - (X + R)) + R + (D - c) * (D - c) := by
    have h2 : c + c = 1 := by simp only [c, ← add_smul]; norm_num
    rw [← hcc]
    have hsum : D * c + c * D = D := by rw [hDc, ← add_mul, h2, one_mul]
    calc c * c - X = (D - D * D - (X + R)) + R + (D * D - D * c - c * D + c * c) +
          (-D + (D * c + c * D)) := by abel
      _ = (D - D * D - (X + R)) + R + (D * D - D * c - c * D + c * c) := by rw [hsum]; abel
      _ = _ := by noncomm_ring
  rw [hident]
  rw [hsplit] at h1
  exact (h1.add hrest).add hcen

open Kronecker

theorem sub_kron {m n : Type*} (A B : Matrix m m ℂ) (C : Matrix n n ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply, sub_mul]

theorem kron_sub {m n : Type*} (A : Matrix m m ℂ) (B C : Matrix n n ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply, mul_sub]

variable {c : Type*}


/-- Paper, proof of Lemma 1 (b), operator form:
`Z_ijᴴ Z_ij ≤ I/4 + p q (P_ij P_ji ⊗ I + I ⊗ Q_ij Q_ji)` when `0 ≤ P, Q ≤ I`, `p, q ≥ 0`,
`p² + q² ≤ 1`, `i ≠ j`. -/
theorem Zop_bound [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hIQ : (1 - Q).PosSemidef)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1) (i j : a) (hij : i ≠ j) :
    ((1 / 4 : ℂ) • (1 : Matrix (b × c) (b × c) ℂ) +
      ((p * q : ℝ) : ℂ) • ((blk P i j * blk P j i) ⊗ₖ (1 : Matrix c c ℂ) +
        (1 : Matrix b b ℂ) ⊗ₖ (blk Q i j * blk Q j i)) -
      (Zop P Q p q i j)ᴴ * Zop P Q p q i j).PosSemidef := by
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hQH : Qᴴ = Q := hQ.isHermitian.eq
  have hPc : (blk P i j)ᴴ = blk P j i := by rw [← blk_conjTranspose, hPH]
  have hQc : (blk Q i j)ᴴ = blk Q j i := by rw [← blk_conjTranspose, hQH]
  set A := blk P i j; set A' := blk P j i; set B := blk Q i j; set B' := blk Q j i
  -- PSD pieces
  have h1 : ((1 / 4 : ℂ) • (1 : Matrix b b ℂ) - A' * A).PosSemidef := block_term_le P hP hIP j i hij
  have h2 : ((1 / 4 : ℂ) • (1 : Matrix c c ℂ) - B' * B).PosSemidef := block_term_le Q hQ hIQ j i hij
  have hI_b : (1 : Matrix b b ℂ).PosSemidef := PosSemidef.one
  have hI_c : (1 : Matrix c c ℂ).PosSemidef := PosSemidef.one
  set R := A' ⊗ₖ (1 : Matrix c c ℂ); set T := (1 : Matrix b b ℂ) ⊗ₖ B'
  have hRT : ((R - T)ᴴ * (R - T)).PosSemidef := posSemidef_conjTranspose_mul_self _
  have k1 := (h1.kronecker hI_c).smul (show (0 : ℂ) ≤ ((p ^ 2 : ℝ) : ℂ) by exact_mod_cast sq_nonneg p)
  have k2 := (hI_b.kronecker h2).smul (show (0 : ℂ) ≤ ((q ^ 2 : ℝ) : ℂ) by exact_mod_cast sq_nonneg q)
  have k3 := (PosSemidef.one (n := b × c) (R := ℂ)).smul
    (show (0 : ℂ) ≤ (((1 - p ^ 2 - q ^ 2) / 4 : ℝ) : ℂ) by exact_mod_cast (by linarith))
  have k4 := hRT.smul (show (0 : ℂ) ≤ ((p * q : ℝ) : ℂ) by exact_mod_cast mul_nonneg hp hq)
  have hsum := ((k1.add k2).add k3).add k4
  have e1 : R ᴴ = A ⊗ₖ (1 : Matrix c c ℂ) := by
    simp only [R, conjTranspose_kronecker, conjTranspose_one, ← hPc, conjTranspose_conjTranspose]
  have e2 : T ᴴ = (1 : Matrix b b ℂ) ⊗ₖ B := by
    simp only [T, conjTranspose_kronecker, conjTranspose_one, ← hQc, conjTranspose_conjTranspose]
  have hone : (1 : Matrix (b × c) (b × c) ℂ) = (1 : Matrix b b ℂ) ⊗ₖ (1 : Matrix c c ℂ) :=
    one_kronecker_one.symm
  have hEq : (1 / 4 : ℂ) • (1 : Matrix (b × c) (b × c) ℂ) +
      ((p * q : ℝ) : ℂ) • ((A * A') ⊗ₖ (1 : Matrix c c ℂ) + (1 : Matrix b b ℂ) ⊗ₖ (B * B')) -
      (Zop P Q p q i j)ᴴ * Zop P Q p q i j =
      ((p ^ 2 : ℝ) : ℂ) • (((1 / 4 : ℂ) • (1 : Matrix b b ℂ) - A' * A) ⊗ₖ (1 : Matrix c c ℂ)) +
      ((q ^ 2 : ℝ) : ℂ) • ((1 : Matrix b b ℂ) ⊗ₖ ((1 / 4 : ℂ) • (1 : Matrix c c ℂ) - B' * B)) +
      (((1 - p ^ 2 - q ^ 2) / 4 : ℝ) : ℂ) • (1 : Matrix (b × c) (b × c) ℂ) +
      ((p * q : ℝ) : ℂ) • ((R - T)ᴴ * (R - T)) := by
    have hZ : Zop P Q p q i j = (p : ℂ) • (A ⊗ₖ (1 : Matrix c c ℂ)) +
        (q : ℂ) • ((1 : Matrix b b ℂ) ⊗ₖ B) := rfl
    have hZH : (Zop P Q p q i j)ᴴ = (p : ℂ) • (A' ⊗ₖ (1 : Matrix c c ℂ)) +
        (q : ℂ) • ((1 : Matrix b b ℂ) ⊗ₖ B') := by
      rw [hZ, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_kronecker,
        conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, hPc, hQc]
      simp
    rw [hZH, hZ]
    simp only [conjTranspose_sub,
      e1, e2, R, T, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, ← mul_kronecker_mul, one_mul, mul_one, sub_kron, kron_sub, smul_kronecker,
      kronecker_smul, hone]
    push_cast
    module
  rw [hEq]
  exact hsum

/-! ### Quadratic forms `Re ⟨v, A v⟩` -/

/-- `Re ⟨v, A v⟩`. -/
def qf {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re

theorem qf_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef) (v : n → ℂ) :
    0 ≤ qf A v := (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg v)).1

theorem qf_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    qf (A + B) v = qf A v + qf B v := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    qf (A - B) v = qf A v - qf B v := by
  simp [qf, sub_mulVec, dotProduct_sub]

theorem qf_smul {n : Type*} [Fintype n] (r : ℝ) (A : Matrix n n ℂ) (v : n → ℂ) :
    qf ((r : ℂ) • A) v = r * qf A v := by
  simp [qf, smul_mulVec, dotProduct_smul, Complex.mul_re]

theorem qf_sum {n ι : Type*} [Fintype n] (s : Finset ι) (A : ι → Matrix n n ℂ) (v : n → ℂ) :
    qf (∑ k ∈ s, A k) v = ∑ k ∈ s, qf (A k) v := by
  simp [qf, sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem qf_mono {n : Type*} [Fintype n] {A B : Matrix n n ℂ} (h : (B - A).PosSemidef)
    (v : n → ℂ) : qf A v ≤ qf B v := by
  have := qf_nonneg h v; rw [qf_sub] at this; linarith

theorem normSq_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re = qf (Aᴴ * A) v := by
  simp only [qf, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul]

/-- `−Re⟨u, z⟩ ≤ ¼ ⟨u, u⟩ + ⟨z, z⟩`, from `‖u/2 + z‖² ≥ 0`. -/
theorem neg_re_le {n : Type*} [Fintype n] (u z : n → ℂ) :
    -(star u ⬝ᵥ z).re ≤ (1 / 4) * (star u ⬝ᵥ u).re + (star z ⬝ᵥ z).re := by
  have h := (Complex.le_def.1 (dotProduct_star_self_nonneg ((1 / 2 : ℂ) • u + z))).1
  have hzu : (star z ⬝ᵥ u).re = (star u ⬝ᵥ z).re := by
    rw [← Complex.conj_re]
    congr 1
    change star (star z ⬝ᵥ u) = star u ⬝ᵥ z
    rw [Matrix.star_dotProduct, star_star]
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.mul_re] at h
  norm_num [Complex.star_def] at h
  nlinarith [hzu]


/-! ### Lemma 1 (row dominance) -/


theorem kron_one_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {X : Matrix m m ℂ}
    (hX : X.PosSemidef) : (X ⊗ₖ (1 : Matrix n n ℂ)).PosSemidef := hX.kronecker PosSemidef.one

theorem one_kron_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] {X : Matrix n n ℂ}
    (hX : X.PosSemidef) : ((1 : Matrix m m ℂ) ⊗ₖ X).PosSemidef := PosSemidef.one.kronecker hX

/-- **Lemma 1 (row dominance).** -/
theorem rowDominance [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hIQ : (1 - Q).PosSemidef)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1)
    (w : a → (b × c → ℂ)) (hw : ∀ j, star (w j) ⬝ᵥ w j = 1)
    (i : a) (S : Finset a) (hiS : i ∉ S) :
    0 ≤ Mmat P Q p q w i i + ∑ j ∈ S, Mmat P Q p q w i j := by
  set X : a → Matrix (b × c) (b × c) ℂ := fun j =>
    (blk P i j * blk P j i) ⊗ₖ (1 : Matrix c c ℂ) + (1 : Matrix b b ℂ) ⊗ₖ (blk Q i j * blk Q j i)
  set bj : a → ℝ := fun j => p * q * qf (X j) (w i) with hbj
  have hp1 : p ≤ 1 := by nlinarith
  have hq1 : q ≤ 1 := by nlinarith
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hQH : Qᴴ = Q := hQ.isHermitian.eq
  have hXpsd : ∀ j, (X j).PosSemidef := by
    intro j
    have e1 : blk P j i = (blk P i j)ᴴ := by rw [← blk_conjTranspose, hPH]
    have e2 : blk Q j i = (blk Q i j)ᴴ := by rw [← blk_conjTranspose, hQH]
    simp only [X, e1, e2]
    exact (kron_one_psd (posSemidef_self_mul_conjTranspose _)).add
      (one_kron_psd (posSemidef_self_mul_conjTranspose _))
  have hb0 : ∀ j, 0 ≤ bj j := fun j => mul_nonneg (mul_nonneg hp hq) (qf_nonneg (hXpsd j) _)
  have hqf1 : qf (1 : Matrix (b × c) (b × c) ℂ) (w i) = 1 := by simp [qf, hw i]
  -- each off-diagonal entry is at least `-b_j`
  have hoff : ∀ j, j ≠ i → -bj j ≤ Mmat P Q p q w i j := by
    intro j hji
    simp only [Mmat, if_neg (Ne.symm hji)]
    set z := Zop P Q p q i j *ᵥ w i
    have hz : (star z ⬝ᵥ z).re ≤ 1 / 4 + bj j := by
      rw [normSq_mulVec]
      have := qf_mono (Zop_bound P Q hP hIP hQ hIQ p q hp hq hpq i j (Ne.symm hji)) (w i)
      have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [h14, qf_add, qf_smul, qf_smul, hqf1] at this
      simpa [bj, X, mul_assoc] using this
    have h := neg_re_le (w j) z
    rw [hw j] at h
    simp only [Complex.one_re] at h
    linarith
  -- the diagonal entry dominates the sum of all `b_j`
  have hdiag : ∑ j ∈ univ.erase i, bj j ≤ Mmat P Q p q w i i := by
    simp only [Mmat, ↓reduceIte]
    have hZii : (star (w i) ⬝ᵥ (Zop P Q p q i i *ᵥ w i)).re =
        p * qf (blk P i i ⊗ₖ (1 : Matrix c c ℂ)) (w i) +
        q * qf ((1 : Matrix b b ℂ) ⊗ₖ blk Q i i) (w i) := by
      rw [← qf_smul, ← qf_smul, ← qf_add]; rfl
    rw [hZii]
    have hsumX : ∑ j ∈ univ.erase i, bj j = p * q * qf (∑ j ∈ univ.erase i, X j) (w i) := by
      rw [qf_sum, Finset.mul_sum]
    rw [hsumX]
    have hle : qf (∑ j ∈ univ.erase i, X j) (w i) ≤
        qf (blk P i i ⊗ₖ (1 : Matrix c c ℂ)) (w i) + qf ((1 : Matrix b b ℂ) ⊗ₖ blk Q i i) (w i) := by
      rw [← qf_add]
      apply qf_mono
      have h1 := kron_one_psd (n := c) (block_sum_le P hP hIP i)
      have h2 := one_kron_psd (m := b) (block_sum_le Q hQ hIQ i)
      have := h1.add h2
      convert this using 1
      simp only [X, Finset.sum_add_distrib, sub_kron, kron_sub]
      have e3 : ∑ j ∈ univ.erase i, (blk P i j * blk P j i) ⊗ₖ (1 : Matrix c c ℂ) =
          (∑ j ∈ univ.erase i, blk P i j * blk P j i) ⊗ₖ (1 : Matrix c c ℂ) := by
        ext x y; simp [kroneckerMap_apply, Matrix.sum_apply]; rw [← Finset.sum_mul]; ring
      have e4 : ∑ j ∈ univ.erase i, (1 : Matrix b b ℂ) ⊗ₖ (blk Q i j * blk Q j i) =
          (1 : Matrix b b ℂ) ⊗ₖ (∑ j ∈ univ.erase i, blk Q i j * blk Q j i) := by
        ext x y; simp [kroneckerMap_apply, Matrix.sum_apply]; rw [← Finset.mul_sum]; ring
      rw [e3, e4]; abel
    have hA0 := qf_nonneg (kron_one_psd (n := c) (blk_psd P hP i)) (w i)
    have hB0 := qf_nonneg (one_kron_psd (m := b) (blk_psd Q hQ i)) (w i)
    have hX0 := qf_nonneg (posSemidef_sum (univ.erase i) fun j _ => hXpsd j) (w i)
    have k1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hp hq)
    have k2 := mul_nonneg (mul_nonneg hp hA0) (sub_nonneg.2 hq1)
    have k3 := mul_nonneg (mul_nonneg hq hB0) (sub_nonneg.2 hp1)
    nlinarith
  -- combine
  have hS : S ⊆ univ.erase i := fun j hj => mem_erase.2 ⟨fun h => hiS (h ▸ hj), mem_univ j⟩
  calc (0 : ℝ) ≤ Mmat P Q p q w i i - ∑ j ∈ univ.erase i, bj j := by linarith
    _ ≤ Mmat P Q p q w i i - ∑ j ∈ S, bj j := by
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ => hb0 j]
    _ ≤ Mmat P Q p q w i i + ∑ j ∈ S, Mmat P Q p q w i j := by
        have : ∑ j ∈ S, -bj j ≤ ∑ j ∈ S, Mmat P Q p q w i j :=
          Finset.sum_le_sum fun j hj => hoff j (fun h => hiS (h ▸ hj))
        simp only [Finset.sum_neg_distrib] at this
        linarith


section Copos


/-- Copositivity from row dominance (proof of Theorem 1, final step). If `M` is a real symmetric
matrix such that every row satisfies `M i i + ∑_{j ∈ S} M i j ≥ 0` for every set `S` of indices
other than `i`, then `tᵀ M t ≥ 0` for every `t` with nonnegative entries. -/
theorem copositive_of_rowDominance {n : Type*} [Fintype n] [DecidableEq n]
    (M : n → n → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i (S : Finset n), i ∉ S → 0 ≤ M i i + ∑ j ∈ S, M i j)
    (t : n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    0 ≤ ∑ i, ∑ j, t i * t j * M i j := by
  classical
  -- symmetric off-diagonal negative part
  set g : n → n → ℝ := fun i j => if i = j then 0 else min (M i j) 0 with hg
  have hgsym : ∀ i j, g i j = g j i := by
    intro i j; simp only [hg]; by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), hsym]
  have hterm : ∀ i j, (if i = j then t i * t i * M i i else 0) +
      (t i * t i / 2 + t j * t j / 2) * g i j ≤ t i * t j * M i j := by
    intro i j
    simp only [hg]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg h, zero_add]
      have h1 : t i * t j ≤ t i * t i / 2 + t j * t j / 2 := by nlinarith [sq_nonneg (t i - t j)]
      have h0 : 0 ≤ t i * t j := mul_nonneg (ht i) (ht j)
      rcases le_total (M i j) 0 with hm | hm
      · rw [min_eq_left hm]; nlinarith
      · rw [min_eq_right hm]; nlinarith
  -- row sums of g are sums over the negative entries
  have hrowg : ∀ i, 0 ≤ M i i + ∑ j, g i j := by
    intro i
    have : ∑ j, g i j = ∑ j ∈ univ.filter (fun j => j ≠ i ∧ M i j < 0), M i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      simp only [hg]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h]
        by_cases hm : M i j < 0
        · rw [min_eq_left hm.le, if_pos ⟨Ne.symm h, hm⟩]
        · rw [min_eq_right (not_lt.1 hm), if_neg (by tauto)]
    rw [this]; exact hrow i _ (by simp)
  have hsum : ∑ i, ∑ j, ((if i = j then t i * t i * M i i else 0) +
      (t i * t i / 2 + t j * t j / 2) * g i j) = ∑ i, t i * t i * (M i i + ∑ j, g i j) := by
    have hswap : ∑ i, ∑ j, t j * t j / 2 * g i j = ∑ i, ∑ j, t i * t i / 2 * g i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hgsym]
    simp only [Finset.sum_add_distrib, add_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      hswap, mul_add, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  calc (0 : ℝ) ≤ ∑ i, t i * t i * (M i i + ∑ j, g i j) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (hrowg i)
    _ = _ := hsum.symm
    _ ≤ ∑ i, ∑ j, t i * t j * M i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j


end Copos

section Neg
variable {n : Type*} [Fintype n] [DecidableEq n]





theorem spec (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    H = (↑hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun k => (hH.eigenvalues k : ℂ)) *
      star (↑hH.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]; rfl

theorem trace_conj_diag (P V : Matrix n n ℂ) (d : n → ℂ) :
    trace (P * (V * diagonal d * star V)) = ∑ k, (star V * P * V) k k * d k := by
  have : trace (P * (V * diagonal d * star V)) = trace (star V * P * V * diagonal d) := by
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [this]; simp only [trace, Matrix.diag, mul_diagonal]

theorem unit_facts (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    star (↑hH.eigenvectorUnitary : Matrix n n ℂ) * (↑hH.eigenvectorUnitary : Matrix n n ℂ) = 1 ∧
    (↑hH.eigenvectorUnitary : Matrix n n ℂ) * star (↑hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩

/-- (M5a) For `0 ≤ P ≤ I`, `Re Tr(P H) ≥ −N(H)`. -/
theorem neg_negativity_le (H P : Matrix n n ℂ) (hH : H.IsHermitian) (hP : P.PosSemidef)
    (hIP : (1 - P).PosSemidef) : -negativity H ≤ (trace (P * H)).re := by
  obtain ⟨hVV, -⟩ := unit_facts H hH
  set V : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  have hHV : P * H = P * (V * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star V) := by
    rw [← spec H hH]
  rw [hHV, trace_conj_diag]
  have h1 : (star V * P * V).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using hP.conjTranspose_mul_mul_same V
  have h2 : (1 - star V * P * V).PosSemidef := by
    have := hIP.conjTranspose_mul_mul_same V
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hVV] at this
    exact this
  rw [Complex.re_sum, negativity, dif_pos hH, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro k _
  have hc0 : 0 ≤ (star V * P * V) k k := h1.diag_nonneg
  have hc1 := h2.diag_nonneg (i := k)
  rw [Matrix.sub_apply, one_apply_eq] at hc1
  set c := (star V * P * V) k k
  have hre0 : 0 ≤ c.re := (Complex.le_def.1 hc0).1
  have hre1 : c.re ≤ 1 := by
    have := (Complex.le_def.1 hc1).1; simp at this; linarith
  have him : c.im = 0 := ((Complex.le_def.1 hc0).2).symm
  have : (c * (hH.eigenvalues k : ℂ)).re = c.re * hH.eigenvalues k := by
    simp [Complex.mul_re, him]
  rw [this]
  rcases le_total 0 (hH.eigenvalues k) with hl | hl
  · rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; nlinarith

/-- (M5b) The projector onto the negative eigenspace attains `−N(H)`. -/
theorem exists_negProj (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (trace (P * H)).re = -negativity H := by
  obtain ⟨hVV, hVV'⟩ := unit_facts H hH
  set V : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  set e : n → ℂ := fun k => if hH.eigenvalues k < 0 then 1 else 0
  have hconj : ∀ d : n → ℂ, (∀ k, 0 ≤ d k) → (V * diagonal d * star V).PosSemidef := by
    intro d hd
    have := (PosSemidef.diagonal (d := d) hd).mul_mul_conjTranspose_same V
    simpa [Matrix.star_eq_conjTranspose] using this
  refine ⟨V * diagonal e * star V, hconj e fun k => by simp only [e]; split_ifs <;> norm_num,
    ?_, ?_⟩
  · have heq : 1 - V * diagonal e * star V = V * diagonal (fun k => 1 - e k) * star V := by
      have : diagonal (fun k => 1 - e k) = 1 - diagonal e := by
        rw [← diagonal_one, diagonal_sub]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVV']
    rw [heq]; exact hconj _ fun k => by simp only [e]; split_ifs <;> norm_num
  · have hHV : V * diagonal e * star V * H =
        V * diagonal e * star V * (V * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star V) := by
      rw [← spec H hH]
    rw [hHV, trace_conj_diag, Complex.re_sum, negativity, dif_pos hH, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hk : (star V * (V * diagonal e * star V) * V) k k = e k := by
      have : star V * (V * diagonal e * star V) * V = diagonal e := by
        rw [← mul_assoc, ← mul_assoc, hVV, Matrix.one_mul, mul_assoc, hVV, Matrix.mul_one]
      rw [this, diagonal_apply_eq]
    rw [hk]; simp only [e]
    split_ifs with h
    · simp only [one_mul, Complex.ofReal_re]; rw [max_eq_right (by linarith), neg_neg]
    · simp only [zero_mul, Complex.zero_re]; rw [max_eq_left (by linarith), neg_zero]


end Neg


/-! ### Three-party states -/

section Tripartite
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]





/-- The `A`-components of `ψ`: `ψ = ∑_i |i⟩ ⊗ Ψ i`. -/
def comp (ψ : a × (b × c) → ℂ) (i : a) : b × c → ℂ := fun v => ψ (i, v)

omit [DecidableEq a] [DecidableEq b] in
/-- Identity behind Eq. (2), `B` part: `Tr(P ρ_AB^{T_A}) = ∑_{ij} ⟨Ψ_j|(P_ij ⊗ I)|Ψ_i⟩`. -/
theorem trace_P_ptA_rhoAB (P : Matrix (a × b) (a × b) ℂ) (ψ : a × (b × c) → ℂ) :
    trace (P * ptA (rhoAB ψ)) = ∑ i, ∑ j,
      star (comp ψ j) ⬝ᵥ ((blk P i j ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ comp ψ i) := by
  simp only [trace, Matrix.diag, mul_apply, ptA, rhoAB, comp, blk, dotProduct, mulVec,
    kroneckerMap_apply, one_apply, Fintype.sum_prod_type, Pi.star_apply]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [DecidableEq a] [DecidableEq c] in
/-- Identity behind Eq. (2), `C` part: `Tr(Q ρ_AC^{T_A}) = ∑_{ij} ⟨Ψ_j|(I ⊗ Q_ij)|Ψ_i⟩`. -/
theorem trace_Q_ptA_rhoAC (Q : Matrix (a × c) (a × c) ℂ) (ψ : a × (b × c) → ℂ) :
    trace (Q * ptA (rhoAC ψ)) = ∑ i, ∑ j,
      star (comp ψ j) ⬝ᵥ (((1 : Matrix b b ℂ) ⊗ₖ blk Q i j) *ᵥ comp ψ i) := by
  simp only [trace, Matrix.diag, mul_apply, ptA, rhoAC, comp, blk, dotProduct, mulVec,
    kroneckerMap_apply, one_apply, Fintype.sum_prod_type, Pi.star_apply]
  simp only [ite_mul, zero_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hR : ∀ x z, (∑ x2, ∑ u, if x = x2 then Q (i, z) (j, u) * ψ (i, x2, u) else 0) =
      ∑ u, Q (i, z) (j, u) * ψ (i, x, u) := by
    intro x z; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
  simp only [hR, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  ring

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem dot_conjT {n : Type*} [Fintype n] (A : Matrix n n ℂ) (u v : n → ℂ) :
    star u ⬝ᵥ (Aᴴ *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ u)) := by
  simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype a] [DecidableEq a] in
theorem Zop_conjT (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hPH : Pᴴ = P) (hQH : Qᴴ = Q) (p q : ℝ) (i j : a) :
    (Zop P Q p q i j)ᴴ = Zop P Q p q j i := by
  have hPc : (blk P i j)ᴴ = blk P j i := by rw [← blk_conjTranspose, hPH]
  have hQc : (blk Q i j)ᴴ = blk Q j i := by rw [← blk_conjTranspose, hQH]
  simp only [Zop, conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker,
    conjTranspose_one, hPc, hQc]
  simp

omit [Fintype a] in
theorem Mmat_symm (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hPH : Pᴴ = P) (hQH : Qᴴ = Q) (p q : ℝ) (w : a → (b × c → ℂ)) (i j : a) :
    Mmat P Q p q w i j = Mmat P Q p q w j i := by
  by_cases h : i = j
  · subst h; rfl
  simp only [Mmat, if_neg h, if_neg (Ne.symm h)]
  congr 1
  rw [← Zop_conjT P Q hPH hQH p q j i, dot_conjT, Complex.star_def, Complex.conj_re]

/-- Norm of the `i`-th `A`-component. -/
noncomputable def sN (ψ : a × (b × c) → ℂ) (i : a) : ℝ :=
  Real.sqrt ((star (comp ψ i) ⬝ᵥ comp ψ i).re)

theorem dot_self_re_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ v).re :=
  (Complex.le_def.1 (dotProduct_star_self_nonneg v)).1

theorem dot_self_im {n : Type*} [Fintype n] (v : n → ℂ) : (star v ⬝ᵥ v).im = 0 :=
  ((Complex.le_def.1 (dotProduct_star_self_nonneg v)).2).symm

/-- Unit vector in the direction of the `i`-th component (or `v0` if it vanishes). -/
noncomputable def wv (ψ : a × (b × c) → ℂ) (v0 : b × c → ℂ) (i : a) : b × c → ℂ :=
  if sN ψ i = 0 then v0 else ((sN ψ i : ℂ)⁻¹) • comp ψ i

omit [Fintype a] [DecidableEq a] [DecidableEq b] [DecidableEq c] in
theorem comp_eq_smul_wv (ψ : a × (b × c) → ℂ) (v0 : b × c → ℂ) (i : a) :
    comp ψ i = (sN ψ i : ℂ) • wv ψ v0 i := by
  unfold wv
  split_ifs with h
  · have h0 : (star (comp ψ i) ⬝ᵥ comp ψ i).re = 0 := by
      have := Real.sqrt_eq_zero (dot_self_re_nonneg (comp ψ i)); rw [sN] at h; exact this.1 h
    have hz : star (comp ψ i) ⬝ᵥ comp ψ i = 0 := Complex.ext h0 (dot_self_im _)
    rw [dotProduct_star_self_eq_zero] at hz
    rw [hz, h]; simp
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

omit [Fintype a] [DecidableEq a] [DecidableEq b] [DecidableEq c] in
theorem wv_unit (ψ : a × (b × c) → ℂ) (v0 : b × c → ℂ) (hv0 : star v0 ⬝ᵥ v0 = 1) (i : a) :
    star (wv ψ v0 i) ⬝ᵥ wv ψ v0 i = 1 := by
  unfold wv
  split_ifs with h
  · exact hv0
  · have hs : (sN ψ i) ^ 2 = (star (comp ψ i) ⬝ᵥ comp ψ i).re := Real.sq_sqrt (dot_self_re_nonneg _)
    have hc : star (comp ψ i) ⬝ᵥ comp ψ i = ((sN ψ i) ^ 2 : ℝ) := by
      rw [hs]; exact Complex.ext (by simp) (by simp [dot_self_im])
    rw [star_smul, smul_dotProduct, dotProduct_smul, hc]
    have hne : (sN ψ i : ℂ) ≠ 0 := by exact_mod_cast h
    simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp

/-- Step A: for every `ψ` (in the computational basis of `A`) and every pair of witnesses,
`0 ≤ ∑_{i≠j} s_i s_j / 2 + p Re Tr(P ρ_AB^{T_A}) + q Re Tr(Q ρ_AC^{T_A})`. -/
theorem stepA_witness (ψ : a × (b × c) → ℂ) (v0 : b × c → ℂ) (hv0 : star v0 ⬝ᵥ v0 = 1)
    (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hIQ : (1 - Q).PosSemidef)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1) :
    0 ≤ ∑ i, ∑ j, (if i = j then 0 else sN ψ i * sN ψ j / 2) +
      p * (trace (P * ptA (rhoAB ψ))).re + q * (trace (Q * ptA (rhoAC ψ))).re := by
  set w := wv ψ v0
  set s := sN ψ
  have hw : ∀ j, star (w j) ⬝ᵥ w j = 1 := wv_unit ψ v0 hv0
  have hcop := copositive_of_rowDominance (Mmat P Q p q w)
    (Mmat_symm P Q hP.isHermitian.eq hQ.isHermitian.eq p q w)
    (rowDominance P Q hP hIP hQ hIQ p q hp hq hpq w hw) s (fun i => Real.sqrt_nonneg _)
  convert hcop using 1
  have hcomp : ∀ i, comp ψ i = (s i : ℂ) • w i := comp_eq_smul_wv ψ v0
  have hZ : ∀ i j, (star (comp ψ j) ⬝ᵥ (Zop P Q p q i j *ᵥ comp ψ i)).re =
      s i * s j * (star (w j) ⬝ᵥ (Zop P Q p q i j *ᵥ w i)).re := by
    intro i j
    rw [hcomp i, hcomp j, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [Complex.mul_re]; ring
  have htr : p * (trace (P * ptA (rhoAB ψ))).re + q * (trace (Q * ptA (rhoAC ψ))).re =
      ∑ i, ∑ j, (star (comp ψ j) ⬝ᵥ (Zop P Q p q i j *ᵥ comp ψ i)).re := by
    rw [trace_P_ptA_rhoAB, trace_Q_ptA_rhoAC, Complex.re_sum, Complex.re_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Zop, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      smul_eq_mul, Complex.re_ofReal_mul]
  rw [add_assoc, htr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hZ]
  by_cases h : i = j
  · subst h; simp [Mmat]
  · simp only [Mmat, if_neg h]; ring

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem ptA_herm {m : Type*} (X : Matrix (a × m) (a × m) ℂ) (hX : X.IsHermitian) :
    (ptA X).IsHermitian := by
  ext ⟨i, x⟩ ⟨j, y⟩
  have := congrFun (congrFun hX (j, x)) (i, y)
  simp only [conjTranspose_apply] at this
  simp only [conjTranspose_apply, ptA, ← this]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [DecidableEq c] in
theorem rhoAB_herm (ψ : a × (b × c) → ℂ) : (rhoAB ψ).IsHermitian := by
  ext ix jy
  simp only [conjTranspose_apply, rhoAB, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

omit [Fintype a] [DecidableEq a] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem rhoAC_herm (ψ : a × (b × c) → ℂ) : (rhoAC ψ).IsHermitian := by
  ext iz ju
  simp only [conjTranspose_apply, rhoAC, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

theorem negativity_nonneg {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    0 ≤ negativity H := by
  unfold negativity; split_ifs
  · exact Finset.sum_nonneg fun k _ => le_max_left _ _
  · exact le_rfl

/-- **Step A.** For every `ψ` and every orthonormal basis of `A` (here the computational one),
`√(N_AB² + N_AC²) ≤ ∑_{i≠j} ‖Ψ_i‖ ‖Ψ_j‖ / 2`. -/
theorem stepA (ψ : a × (b × c) → ℂ) (v0 : b × c → ℂ) (hv0 : star v0 ⬝ᵥ v0 = 1) :
    Real.sqrt (negativity (ptA (rhoAB ψ)) ^ 2 + negativity (ptA (rhoAC ψ)) ^ 2) ≤
      ∑ i, ∑ j, (if i = j then 0 else sN ψ i * sN ψ j / 2) := by
  set N1 := negativity (ptA (rhoAB ψ))
  set N2 := negativity (ptA (rhoAC ψ))
  set r := Real.sqrt (N1 ^ 2 + N2 ^ 2)
  have hK : 0 ≤ ∑ i, ∑ j, (if i = j then 0 else sN ψ i * sN ψ j / 2) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  rcases (Real.sqrt_nonneg (N1 ^ 2 + N2 ^ 2)).eq_or_lt with h0 | hpos
  · rw [show r = 0 from h0.symm]; exact hK
  obtain ⟨P, hP, hIP, hPt⟩ := exists_negProj _ (ptA_herm _ (rhoAB_herm ψ))
  obtain ⟨Q, hQ, hIQ, hQt⟩ := exists_negProj _ (ptA_herm _ (rhoAC_herm ψ))
  have hr2 : r ^ 2 = N1 ^ 2 + N2 ^ 2 := Real.sq_sqrt (by positivity)
  have hpq : (N1 / r) ^ 2 + (N2 / r) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
  have h := stepA_witness ψ v0 hv0 P Q hP hIP hQ hIQ (N1 / r) (N2 / r)
    (div_nonneg (negativity_nonneg _) hpos.le) (div_nonneg (negativity_nonneg _) hpos.le) hpq
  rw [hPt, hQt] at h
  have : N1 / r * -N1 + N2 / r * -N2 = -r := by
    have hr0 : r ≠ 0 := hpos.ne'
    rw [show N1 / r * -N1 + N2 / r * -N2 = -((N1 ^ 2 + N2 ^ 2) / r) by ring, ← hr2]
    field_simp
  linarith

/-! ### Step B: lower bound on `N_{A|BC}` for orthogonal components -/

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
/-- Bessel's inequality in dot-product form. -/
theorem bessel {n ι : Type*} [Fintype n] [DecidableEq ι] (T : Finset ι) (w : ι → (n → ℂ))
    (horth : ∀ i ∈ T, ∀ j ∈ T, star (w i) ⬝ᵥ w j = if i = j then 1 else 0) (y : n → ℂ) :
    ∑ j ∈ T, Complex.normSq (star (w j) ⬝ᵥ y) ≤ (star y ⬝ᵥ y).re := by
  let v : T → EuclideanSpace ℂ n := fun j => WithLp.toLp 2 (w j)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, EuclideanSpace.inner_toLp_toLp]
    rw [dotProduct_comm, horth i i.2 j j.2]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
  have hB := hv.sum_inner_products_le (WithLp.toLp 2 y) (s := Finset.univ)
  simp only [v, EuclideanSpace.inner_toLp_toLp] at hB
  have hn : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 = (star y ⬝ᵥ y).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [hn] at hB
  calc ∑ j ∈ T, Complex.normSq (star (w j) ⬝ᵥ y)
      = ∑ j : T, Complex.normSq (star (w j) ⬝ᵥ y) := (Finset.sum_coe_sort T _).symm
    _ ≤ _ := by
      convert hB using 2 with j
      rw [dotProduct_comm, Complex.sq_norm]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem qf_vecMulVec {n : Type*} [Fintype n] (φ x : n → ℂ) :
    (star x ⬝ᵥ (vecMulVec φ (star φ) *ᵥ x)).re = Complex.normSq (star φ ⬝ᵥ x) := by
  rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, star_dotProduct x φ]
  simp [Complex.normSq_apply, Complex.mul_re]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem trace_vecMulVec_mul {n : Type*} [Fintype n] (φ : n → ℂ) (H : Matrix n n ℂ) :
    trace (vecMulVec φ (star φ) * H) = star φ ⬝ᵥ (H *ᵥ φ) := by
  simp only [trace, Matrix.diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The antisymmetric test vector `|i⟩|w_j⟩ − |j⟩|w_i⟩`. -/
def phiv (w : a → (b × c → ℂ)) (i j : a) : a × (b × c) → ℂ :=
  fun kv => (if kv.1 = i then w j kv.2 else 0) - (if kv.1 = j then w i kv.2 else 0)

omit [DecidableEq b] [DecidableEq c] in
theorem phiv_dot (w : a → (b × c → ℂ)) (i j : a) (x : a × (b × c) → ℂ) :
    star (phiv w i j) ⬝ᵥ x =
      star (w j) ⬝ᵥ (fun v => x (i, v)) - star (w i) ⬝ᵥ (fun v => x (j, v)) := by
  simp only [phiv, dotProduct, Pi.star_apply, star_sub, sub_mul, Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  simp [apply_ite star, ite_mul]

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
/-- Quadratic form of `ρ^{T_A}` for the pure state in terms of `A`-components. -/
theorem pure_qf (ψ : a × (b × c) → ℂ) (φ : a × (b × c) → ℂ) :
    star φ ⬝ᵥ (ptA (pureState ψ) *ᵥ φ) = ∑ k, ∑ l,
      (star (fun v => φ (k, v)) ⬝ᵥ comp ψ l) * (star (comp ψ k) ⬝ᵥ (fun v => φ (l, v))) := by
  simp only [dotProduct, mulVec, ptA, pureState, comp, Pi.star_apply, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext v1; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => arg 2; ext v1; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  conv_lhs => arg 2; ext v1; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun v1 _ =>
    Finset.sum_congr rfl fun v2 _ => ?_
  ring

omit [Fintype a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem phiv_comp (w : a → (b × c → ℂ)) (i j k : a) :
    (fun v => phiv w i j (k, v)) = (if k = i then w j else 0) - (if k = j then w i else 0) := by
  ext v; simp only [phiv, Pi.sub_apply]; split_ifs <;> simp

/-- **Step B.** If the `A`-components of `ψ` are mutually orthogonal, then
`∑_{i≠j} ‖Ψ_i‖ ‖Ψ_j‖ / 2 ≤ N_{A|BC}`. -/
theorem stepB (ψ : a × (b × c) → ℂ) (v0 : b × c → ℂ) (hv0 : star v0 ⬝ᵥ v0 = 1)
    (horth : ∀ i j, i ≠ j → star (comp ψ i) ⬝ᵥ comp ψ j = 0) :
    ∑ i, ∑ j, (if i = j then 0 else sN ψ i * sN ψ j / 2) ≤ negativity (ptA (pureState ψ)) := by
  set w := wv ψ v0
  set s := sN ψ
  set S := Finset.univ.filter (fun i => 0 < s i)
  set pairs := (S ×ˢ S).filter (fun ij : a × a => ij.1 ≠ ij.2)
  have hcomp : ∀ i, comp ψ i = (s i : ℂ) • w i := comp_eq_smul_wv ψ v0
  have hs0 : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hon : ∀ i ∈ S, ∀ j ∈ S, star (w i) ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i hi j hj
    split_ifs with h
    · subst h; exact wv_unit ψ v0 hv0 i
    · have h0 := horth i j h
      rw [hcomp i, hcomp j, star_smul, smul_dotProduct, dotProduct_smul] at h0
      have hsi : (s i : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hi).2.ne'
      have hsj : (s j : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hj).2.ne'
      simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at h0
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 hsi
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 hsj
        · exact h2
  have hip1 : ∀ j ∈ S, ∀ l, star (w j) ⬝ᵥ comp ψ l = if l = j then (s j : ℂ) else 0 := by
    intro j hj l
    by_cases hl : l ∈ S
    · rw [hcomp l, dotProduct_smul, hon j hj l hl, smul_eq_mul]
      by_cases h : l = j
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    · have : s l = 0 := by
        have := hs0 l; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
        linarith
      rw [hcomp l, this]
      split_ifs with h
      · subst h; exact absurd hj hl
      · simp
  have hip2 : ∀ j ∈ S, ∀ k, star (comp ψ k) ⬝ᵥ w j = if k = j then (s j : ℂ) else 0 := by
    intro j hj k
    rw [star_dotProduct, hip1 j hj k]
    split_ifs <;> simp
  -- the value of each test vector
  have hval : ∀ p ∈ pairs, (star (phiv w p.1 p.2) ⬝ᵥ (ptA (pureState ψ) *ᵥ phiv w p.1 p.2)) =
      -(2 * s p.1 * s p.2 : ℝ) := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hp, hij⟩ := Finset.mem_filter.1 hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp
    simp only at hi hj hij
    rw [pure_qf]
    simp only [phiv_comp, star_sub, sub_dotProduct, dotProduct_sub]
    have e1 : ∀ k, star (if k = i then w j else (0 : b × c → ℂ)) = if k = i then star (w j) else 0 := by
      intro k; split_ifs <;> simp
    have e2 : ∀ k, star (if k = j then w i else (0 : b × c → ℂ)) = if k = j then star (w i) else 0 := by
      intro k; split_ifs <;> simp
    have ite_dot : ∀ (p : Prop) [Decidable p] (u v : b × c → ℂ),
        (if p then u else 0) ⬝ᵥ v = if p then u ⬝ᵥ v else 0 := by
      intro p _ u v; split_ifs <;> simp
    have dot_ite : ∀ (p : Prop) [Decidable p] (u v : b × c → ℂ),
        u ⬝ᵥ (if p then v else 0) = if p then u ⬝ᵥ v else 0 := by
      intro p _ u v; split_ifs <;> simp
    simp only [e1, e2, ite_dot, dot_ite, hip1 j hj, hip1 i hi, hip2 j hj, hip2 i hi]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, sub_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [hij, Ne.symm hij]
    ring
  set H := ptA (pureState ψ)
  have hH : H.IsHermitian := by
    apply ptA_herm
    ext iv ju; simp [pureState, conjTranspose_apply, mul_comm]
  set F : Matrix (a × (b × c)) (a × (b × c)) ℂ :=
    ∑ p ∈ pairs, vecMulVec (phiv w p.1 p.2) (star (phiv w p.1 p.2))
  have hF : F.PosSemidef := posSemidef_sum _ fun p _ => posSemidef_vecMulVec_self_star _
  set P' : Matrix (a × (b × c)) (a × (b × c)) ℂ := ((1 / 4 : ℝ) : ℂ) • F
  have hP' : P'.PosSemidef := hF.smul (by rw [Complex.le_def]; norm_num)
  -- quadratic form of `F`
  have hqF : ∀ x, qf F x = ∑ p ∈ pairs, Complex.normSq (star (phiv w p.1 p.2) ⬝ᵥ x) := by
    intro x; simp only [F, qf_sum]
    exact Finset.sum_congr rfl fun p _ => qf_vecMulVec _ _
  -- Bessel bound `qf F x ≤ 4 ‖x‖²`
  have hbes : ∀ x : a × (b × c) → ℂ, qf F x ≤ 4 * (star x ⬝ᵥ x).re := by
    intro x
    set xs : a → (b × c → ℂ) := fun k v => x (k, v)
    have hxx : (star x ⬝ᵥ x).re = ∑ k, (star (xs k) ⬝ᵥ xs k).re := by
      simp only [dotProduct, Fintype.sum_prod_type, Complex.re_sum, xs, Pi.star_apply]
    have hB : ∀ k, ∑ j ∈ S, Complex.normSq (star (w j) ⬝ᵥ xs k) ≤ (star (xs k) ⬝ᵥ xs k).re :=
      fun k => bessel S w hon (xs k)
    have hterm : ∀ p ∈ pairs, Complex.normSq (star (phiv w p.1 p.2) ⬝ᵥ x) ≤
        2 * Complex.normSq (star (w p.2) ⬝ᵥ xs p.1) + 2 * Complex.normSq (star (w p.1) ⬝ᵥ xs p.2) := by
      intro p _
      rw [phiv_dot]
      set u := star (w p.2) ⬝ᵥ xs p.1; set v := star (w p.1) ⬝ᵥ xs p.2
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im + v.im)]
    have hsub1 : pairs ⊆ Finset.univ ×ˢ S := fun p hp => by
      obtain ⟨hp, -⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, (Finset.mem_product.1 hp).2⟩
    have hsub2 : pairs ⊆ S ×ˢ Finset.univ := fun p hp => by
      obtain ⟨hp, -⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_product.2 ⟨(Finset.mem_product.1 hp).1, Finset.mem_univ _⟩
    have h1 : ∑ p ∈ pairs, Complex.normSq (star (w p.2) ⬝ᵥ xs p.1) ≤ (star x ⬝ᵥ x).re := by
      calc _ ≤ ∑ p ∈ Finset.univ ×ˢ S, Complex.normSq (star (w p.2) ⬝ᵥ xs p.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Complex.normSq_nonneg _
        _ = ∑ k, ∑ j ∈ S, Complex.normSq (star (w j) ⬝ᵥ xs k) := Finset.sum_product _ _ _
        _ ≤ ∑ k, (star (xs k) ⬝ᵥ xs k).re := Finset.sum_le_sum fun k _ => hB k
        _ = _ := hxx.symm
    have h2 : ∑ p ∈ pairs, Complex.normSq (star (w p.1) ⬝ᵥ xs p.2) ≤ (star x ⬝ᵥ x).re := by
      calc _ ≤ ∑ p ∈ S ×ˢ Finset.univ, Complex.normSq (star (w p.1) ⬝ᵥ xs p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Complex.normSq_nonneg _
        _ = ∑ k, ∑ j ∈ S, Complex.normSq (star (w j) ⬝ᵥ xs k) := by
            rw [Finset.sum_product_right]
        _ ≤ ∑ k, (star (xs k) ⬝ᵥ xs k).re := Finset.sum_le_sum fun k _ => hB k
        _ = _ := hxx.symm
    rw [hqF]
    calc _ ≤ ∑ p ∈ pairs, (2 * Complex.normSq (star (w p.2) ⬝ᵥ xs p.1) +
          2 * Complex.normSq (star (w p.1) ⬝ᵥ xs p.2)) := Finset.sum_le_sum hterm
      _ = 2 * ∑ p ∈ pairs, Complex.normSq (star (w p.2) ⬝ᵥ xs p.1) +
          2 * ∑ p ∈ pairs, Complex.normSq (star (w p.1) ⬝ᵥ xs p.2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hIP' : (1 - P').PosSemidef := by
    have hHerm : (1 - P').IsHermitian := by
      have := hP'.isHermitian
      unfold IsHermitian at this ⊢
      rw [conjTranspose_sub, conjTranspose_one, this]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    rw [Complex.le_def]
    refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self x).symm⟩
    have := hbes x
    have hq : (star x ⬝ᵥ ((1 - P') *ᵥ x)).re = (star x ⬝ᵥ x).re - (1 / 4) * qf F x := by
      have : (star x ⬝ᵥ ((1 - P') *ᵥ x)).re = qf (1 - P') x := rfl
      rw [this, qf_sub, qf_smul]; simp [qf]
    simp only [Complex.zero_re]; rw [hq]; linarith
  -- trace of `P' H`
  have htr : (trace (P' * H)).re = -∑ p ∈ pairs, s p.1 * s p.2 / 2 := by
    simp only [P', F, Matrix.smul_mul, trace_smul, Finset.sum_mul, trace_sum,
      trace_vecMulVec_mul]
    rw [Finset.sum_congr rfl hval]
    simp only [smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.neg_re,
      Complex.ofReal_re, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hK : ∑ i, ∑ j, (if i = j then 0 else s i * s j / 2) = ∑ p ∈ pairs, s p.1 * s p.2 / 2 := by
    rw [← Finset.sum_product' (f := fun i j => if i = j then 0 else s i * s j / 2)]
    rw [Finset.univ_product_univ]
    symm
    rw [show ∑ p ∈ pairs, s p.1 * s p.2 / 2 =
        ∑ p ∈ pairs, (if p.1 = p.2 then 0 else s p.1 * s p.2 / 2) from
      Finset.sum_congr rfl fun p hp => by rw [if_neg (Finset.mem_filter.1 hp).2]]
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨i, j⟩ _ hp
    simp only [pairs, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      not_and, ne_eq] at hp
    split_ifs with h
    · rfl
    · by_cases hi : 0 < s i
      · have hj : ¬ 0 < s j := fun hj => hp ⟨hi, hj⟩ h
        have : s j = 0 := le_antisymm (not_lt.1 hj) (hs0 j)
        simp [this]
      · have : s i = 0 := le_antisymm (not_lt.1 hi) (hs0 i)
        simp [this]
  rw [hK]
  have := neg_negativity_le H P' hH hP' hIP'
  rw [htr] at this
  linarith

/-! ### Step C: rotating the `A` basis -/

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
/-- Negativity is invariant under unitary conjugation (via the variational form). -/
theorem negativity_conj {n : Type*} [Fintype n] [DecidableEq n] (H W : Matrix n n ℂ)
    (hH : H.IsHermitian) (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) :
    negativity (Wᴴ * H * W) = negativity H := by
  have hH' : (Wᴴ * H * W).IsHermitian := by
    unfold IsHermitian at hH ⊢
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  -- one direction for any unitary
  have key : ∀ (G V : Matrix n n ℂ), G.IsHermitian → Vᴴ * V = 1 → V * Vᴴ = 1 →
      (Vᴴ * G * V).IsHermitian → negativity G ≤ negativity (Vᴴ * G * V) := by
    intro G V hG hV1 hV2 hG'
    obtain ⟨P, hP, hIP, hPt⟩ := exists_negProj G hG
    have h1 : (Vᴴ * P * V).PosSemidef := hP.conjTranspose_mul_mul_same V
    have h2 : (1 - Vᴴ * P * V).PosSemidef := by
      have := hIP.conjTranspose_mul_mul_same V
      rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV1] at this
    have := neg_negativity_le (Vᴴ * G * V) (Vᴴ * P * V) hG' h1 h2
    have htr : trace (Vᴴ * P * V * (Vᴴ * G * V)) = trace (P * G) := by
      have : Vᴴ * P * V * (Vᴴ * G * V) = Vᴴ * (P * G) * V := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hV2, Matrix.one_mul]
      rw [this, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hV2, Matrix.mul_one]
    rw [htr, hPt] at this
    linarith
  apply le_antisymm
  · have h := key (Wᴴ * H * W) Wᴴ hH' (by rw [conjTranspose_conjTranspose, hW2])
      (by rw [conjTranspose_conjTranspose, hW1]) (by
        have : Wᴴᴴ * (Wᴴ * H * W) * Wᴴ = H := by
          rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
          rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
        rw [this]; exact hH)
    have : Wᴴᴴ * (Wᴴ * H * W) * Wᴴ = H := by
      rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
    rwa [this] at h
  · exact key H W hH hW1 hW2 hH'

omit [DecidableEq a] [DecidableEq b] [Fintype c] [DecidableEq c] in
/-- Partial transpose of a locally rotated matrix. -/
theorem ptA_rot {m : Type*} [Fintype m] [DecidableEq m] (V : Matrix a a ℂ)
    (X X' : Matrix (a × m) (a × m) ℂ)
    (hX : ∀ k x l y, X' (k, x) (l, y) = ∑ i, ∑ j, V i k * star (V j l) * X (i, x) (j, y)) :
    ptA X' = (V ⊗ₖ (1 : Matrix m m ℂ))ᴴ * ptA X * (V ⊗ₖ (1 : Matrix m m ℂ)) := by
  ext ⟨k, x⟩ ⟨l, y⟩
  simp only [ptA, hX, mul_apply, conjTranspose_apply, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type]
  simp only [apply_ite star, star_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] in
theorem kron_unitary {m : Type*} [Fintype m] [DecidableEq m] (V : Matrix a a ℂ) (hV1 : Vᴴ * V = 1)
    (hV2 : V * Vᴴ = 1) :
    (V ⊗ₖ (1 : Matrix m m ℂ))ᴴ * (V ⊗ₖ (1 : Matrix m m ℂ)) = 1 ∧
    (V ⊗ₖ (1 : Matrix m m ℂ)) * (V ⊗ₖ (1 : Matrix m m ℂ))ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, hV1,
    hV2, Matrix.one_mul, one_kronecker_one]
  exact ⟨rfl, rfl⟩

/-- The state with its `A` factor rotated by `V`: `ψ'(k, v) = ∑_i V i k ψ(i, v)`. -/
def rot (V : Matrix a a ℂ) (ψ : a × (b × c) → ℂ) : a × (b × c) → ℂ :=
  fun kv => ∑ i, V i kv.1 * ψ (i, kv.2)

theorem negs_rot (V : Matrix a a ℂ) (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    (ψ : a × (b × c) → ℂ) :
    negativity (ptA (rhoAB (rot V ψ))) = negativity (ptA (rhoAB ψ)) ∧
    negativity (ptA (rhoAC (rot V ψ))) = negativity (ptA (rhoAC ψ)) ∧
    negativity (ptA (pureState (rot V ψ))) = negativity (ptA (pureState ψ)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := kron_unitary (m := b) V hV1 hV2
    rw [ptA_rot V (rhoAB ψ) _ (fun k x l y => ?_), negativity_conj _ _
      (ptA_herm _ (rhoAB_herm ψ)) h1 h2]
    simp only [rhoAB, rot, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
  · obtain ⟨h1, h2⟩ := kron_unitary (m := c) V hV1 hV2
    rw [ptA_rot V (rhoAC ψ) _ (fun k x l y => ?_), negativity_conj _ _
      (ptA_herm _ (rhoAC_herm ψ)) h1 h2]
    simp only [rhoAC, rot, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => by ring
  · obtain ⟨h1, h2⟩ := kron_unitary (m := b × c) V hV1 hV2
    have hpH : (pureState ψ).IsHermitian := by
      ext iv ju; simp [pureState, conjTranspose_apply, mul_comm]
    rw [ptA_rot V (pureState ψ) _ (fun k x l y => ?_), negativity_conj _ _
      (ptA_herm _ hpH) h1 h2]
    simp only [pureState, rot, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
theorem rot_comp_dot (V : Matrix a a ℂ) (ψ : a × (b × c) → ℂ) (k l : a) :
    star (comp (rot V ψ) k) ⬝ᵥ comp (rot V ψ) l =
      (Vᴴ * Matrix.of (fun i j => star (comp ψ i) ⬝ᵥ comp ψ j) * V) k l := by
  simp only [comp, rot, dotProduct, mul_apply, conjTranspose_apply, Matrix.of_apply, Pi.star_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **Theorem 1 (He–Vidal conjecture, Lyu 2026).** For every pure state `ψ` of three parties
with finite-dimensional spaces, `N_AB² + N_AC² ≤ N_{A|BC}²`. -/
theorem he_vidal (ψ : a × (b × c) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    negativity (ptA (rhoAB ψ)) ^ 2 + negativity (ptA (rhoAC ψ)) ^ 2 ≤
      negativity (ptA (pureState ψ)) ^ 2 := by
  -- a unit vector on `B ⊗ C`
  obtain ⟨⟨i0, v⟩, -⟩ : ∃ iv : a × (b × c), ψ iv ≠ 0 := by
    by_contra h; simp only [ne_eq, not_exists, not_not] at h
    have : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct, h]
    rw [hψ] at this; exact one_ne_zero this
  set v0 : b × c → ℂ := Pi.single v 1
  have hv0 : star v0 ⬝ᵥ v0 = 1 := by simp [v0, dotProduct, Pi.single_apply]
  -- rotate `A` to make the components orthogonal
  set K : Matrix a a ℂ := Matrix.of fun i j => star (comp ψ i) ⬝ᵥ comp ψ j
  have hK : K.IsHermitian := by
    ext i j; simp only [K, conjTranspose_apply, Matrix.of_apply]; rw [star_dotProduct, star_star]
  set V : Matrix a a ℂ := ↑hK.eigenvectorUnitary
  obtain ⟨hVV, hVV'⟩ := unit_facts K hK
  have hV1 : Vᴴ * V = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hVV
  have hV2 : V * Vᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hVV'
  have hdiag : Vᴴ * K * V = diagonal (fun k => (hK.eigenvalues k : ℂ)) := by
    have h := spec K hK
    rw [← Matrix.star_eq_conjTranspose]
    conv_lhs => rw [h]
    simp only [Matrix.mul_assoc]
    rw [hVV, Matrix.mul_one, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  set ψ' := rot V ψ
  have horth : ∀ k l, k ≠ l → star (comp ψ' k) ⬝ᵥ comp ψ' l = 0 := by
    intro k l hkl
    rw [rot_comp_dot, show Matrix.of (fun i j => star (comp ψ i) ⬝ᵥ comp ψ j) = K from rfl, hdiag,
      diagonal_apply_ne _ hkl]
  obtain ⟨e1, e2, e3⟩ := negs_rot V hV1 hV2 ψ
  have hA := stepA ψ' v0 hv0
  have hB := stepB ψ' v0 hv0 horth
  rw [e1, e2, e3] at *
  have hle := hA.trans hB
  have hN := negativity_nonneg (ptA (pureState ψ))
  have hsq := Real.sq_sqrt (show 0 ≤ negativity (ptA (rhoAB ψ)) ^ 2 +
    negativity (ptA (rhoAC ψ)) ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (negativity (ptA (rhoAB ψ)) ^ 2 + negativity (ptA (rhoAC ψ)) ^ 2)]

end Tripartite

end LNP

open LyuNegativity

theorem solution {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ)
    (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (hQ : Q.PosSemidef) (hIQ : (1 - Q).PosSemidef)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 + q ^ 2 ≤ 1)
    (w : a → (b × c → ℂ)) (hw : ∀ j, star (w j) ⬝ᵥ w j = 1)
    (i : a) (S : Finset a) (hiS : i ∉ S) :
    0 ≤ Mmat P Q p q w i i + ∑ j ∈ S, Mmat P Q p q w i j :=
  LNP.rowDominance P Q hP hIP hQ hIQ p q hp hq hpq w hw i S hiS
