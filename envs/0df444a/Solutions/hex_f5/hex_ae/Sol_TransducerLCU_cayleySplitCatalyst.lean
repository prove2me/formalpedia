-- Prove2me | solution 1 for TransducerLCU.cayleySplitCatalyst
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:20:28.210438+00:00
-- url     : https://prove2.me/submissions/ed8ae0ec-49ee-4409-9b9d-e255a1adb991

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
import Theorems.hex_59.hex_12.Thm_TransducerLCU_cayleySelectSandwich
import Theorems.hex_87.hex_a8.Thm_TransducerLCU_selectedClockCatalystGraph

open Matrix TransducerLCU
open scoped Kronecker ComplexOrder

attribute [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

private def ixBlocks {Ix H : Type} [DecidableEq Ix] (M : Ix → Matrix H H ℂ) :
    Matrix (Ix × H) (Ix × H) ℂ :=
  (Matrix.blockDiagonal M).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private theorem ixBlocks_entry {Ix H : Type} [DecidableEq Ix] (M : Ix → Matrix H H ℂ)
    (x y : Ix × H) : ixBlocks M x y = if x.1 = y.1 then M x.1 x.2 y.2 else 0 := rfl

private theorem ixBlocks_mul {Ix H : Type} [Fintype Ix] [Fintype H] [DecidableEq Ix]
    (M N : Ix → Matrix H H ℂ) :
    ixBlocks M * ixBlocks N = ixBlocks (fun j => M j * N j) := by
  unfold ixBlocks
  rw [Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

private theorem ixBlocks_star {Ix H : Type} [DecidableEq Ix] (M : Ix → Matrix H H ℂ) :
    (ixBlocks M)ᴴ = ixBlocks (fun j => (M j)ᴴ) := by
  unfold ixBlocks
  rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

private theorem ixBlocks_one {Ix H : Type} [DecidableEq Ix] [DecidableEq H] :
    ixBlocks (fun _ : Ix => (1 : Matrix H H ℂ)) = 1 := by
  unfold ixBlocks
  change (Matrix.blockDiagonal (1 : Ix → Matrix H H ℂ)).submatrix _ _ = _
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

private theorem selectUnitary {Ix H : Type} [Fintype Ix] [DecidableEq Ix] [Fintype H] [DecidableEq H]
    {r : ℕ} (D : SharedCircuits H Ix r) (P : Fin r → Matrix H H ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup H ℂ) : D.selQ P ∈ Matrix.unitaryGroup _ ℂ := by
  have hQ (j : D.SelIdx) : D.Q P j.1 j.2 ∈ Matrix.unitaryGroup H ℂ := by
    unfold SharedCircuits.Q
    split_ifs
    · apply Matrix.mem_unitaryGroup_iff.mpr
      change (P (D.label j.1 j.2).1)ᴴ * ((P (D.label j.1 j.2).1)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hP _)
    · exact hP _
  apply Matrix.mem_unitaryGroup_iff.mpr
  change ixBlocks (fun j : D.SelIdx => D.Q P j.1 j.2) *
    (ixBlocks (fun j : D.SelIdx => D.Q P j.1 j.2))ᴴ = 1
  rw [ixBlocks_star, ixBlocks_mul]
  have h : (fun j : D.SelIdx => D.Q P j.1 j.2 * (D.Q P j.1 j.2)ᴴ) = fun _ => 1 :=
    funext fun j => Matrix.mem_unitaryGroup_iff.mp (hQ j)
  rw [h, ixBlocks_one]

private theorem diagonalPathsUnitary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup B ℂ) :
    Matrix.fromBlocks (1 : Matrix A A ℂ) 0 0 U ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change Matrix.fromBlocks (1 : Matrix A A ℂ) 0 0 U *
    (Matrix.fromBlocks (1 : Matrix A A ℂ) 0 0 U)ᴴ = 1
  have hh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hh, Matrix.fromBlocks_one]

private theorem unitaryReindexCayley {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup B ℂ) (e : A ≃ B) :
    U.submatrix e e ∈ Matrix.unitaryGroup A ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change U.submatrix e e * (U.submatrix e e)ᴴ = 1
  have hh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hh,
    Matrix.submatrix_one_equiv]

private def insertPublic {Sys Sig Ix : Type} (i0 : Ix) (sig0 : Sig) [DecidableEq Sys]
    [DecidableEq Sig] [DecidableEq Ix] : Matrix (Ix × (Sig × Sys)) Sys ℂ :=
  fun x a => if x = (i0, sig0, a) then 1 else 0

private theorem extractPublic {Sys Sig Ix Z : Type} [Fintype Sys] [DecidableEq Sys]
    [Fintype Sig] [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix]
    (i0 : Ix) (sig0 : Sig) (M : Matrix (Ix × (Sig × Sys)) Z ℂ) :
    ((insertPublic i0 sig0)ᴴ * M : Matrix Sys Z ℂ) = M.submatrix (fun a => (i0, sig0, a)) id := by
  ext a b
  rw [Matrix.mul_apply]
  simp [insertPublic, Matrix.conjTranspose_apply, ite_mul, Finset.sum_ite_eq']

private theorem insertPublic_gram {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys]
    [Fintype Sig] [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix]
    (i0 : Ix) (sig0 : Sig) :
    (insertPublic (Sys := Sys) i0 sig0)ᴴ * insertPublic (Sys := Sys) i0 sig0 = (1 : Matrix Sys Sys ℂ) := by
  rw [extractPublic]
  ext a b
  simp [insertPublic, Matrix.one_apply, eq_comm]

private theorem insertPublic_proj {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys]
    [DecidableEq Sig] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) :
    ((insertPublic (Sys := Sys) i0 sig0) * (insertPublic i0 sig0)ᴴ :
      Matrix (Ix × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ) =
      Matrix.of (fun x y : Ix × (Sig × Sys) =>
        if x = y ∧ x.1 = i0 ∧ x.2.1 = sig0 then (1 : ℂ) else 0) := by
  ext ⟨i,s,x⟩ ⟨j,t,y⟩
  rw [Matrix.mul_apply]
  simp [insertPublic, Matrix.conjTranspose_apply, ite_mul, mul_ite, mul_ite,
    Finset.sum_ite_eq', ite_and, and_assoc, and_left_comm, and_comm, eq_comm]
  aesop

private theorem preparedCompression {Sys Sig Ix : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (U : Matrix Ix Ix ℂ) (i0 : Ix) (sig0 : Sig)
    (q : Ix → ℝ) (hq : ∀ j, 0 ≤ q j) (hcol : ∀ j, U j i0 = (Real.sqrt (q j) : ℂ))
    (M : Ix → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    let J := insertPublic (Sys := Sys) i0 sig0
    let B := U ⊗ₖ (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)
    let X : Matrix (Ix × (Sig × Sys)) Sys ℂ := B * J
    (Xᴴ * ixBlocks M * X : Matrix Sys Sys ℂ) = ∑ j, (q j : ℂ) • blockOf (M j) sig0 := by
  dsimp only
  let B := U ⊗ₖ (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)
  let X : Matrix (Ix × (Sig × Sys)) Sys ℂ := B * insertPublic i0 sig0
  have hX (p : Ix × (Sig × Sys)) (a : Sys) :
      X p a = if p.2 = (sig0,a) then U p.1 i0 else 0 := by
    unfold X
    rw [Matrix.mul_apply]
    simp [insertPublic, B, Matrix.one_apply, mul_ite, ite_mul, Finset.sum_ite_eq']
  have hleft (a : Sys) (p : Ix × (Sig × Sys)) :
      (Xᴴ * ixBlocks M) a p = star (U p.1 i0) * M p.1 (sig0,a) p.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply, hX, ixBlocks_entry]
    simp [apply_ite, Finset.sum_ite_eq', ite_mul, mul_ite]
  ext a b
  change (Xᴴ * ixBlocks M * X) a b = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hleft, hX, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcol, Complex.star_def, Complex.conj_ofReal]
  change ((Real.sqrt (q j) : ℂ) * _ ) * (Real.sqrt (q j) : ℂ) = (q j : ℂ) * _
  calc
    _ = ((Real.sqrt (q j) : ℂ) * (Real.sqrt (q j) : ℂ)) * M j (sig0,a) (sig0,b) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hq j)]; rfl

private theorem cayley_inverse {A : Type} [Fintype A] [DecidableEq A]
    (Y : Matrix A A ℂ) (hY : Yᴴ = Y) :
    let L := 1 + Complex.I • Y
    let R := L⁻¹
    L * R = 1 ∧ Rᴴ * R = (1 + Y * Y)⁻¹ ∧ cayley Y = (2 : ℂ) • R - 1 := by
  dsimp only
  let L : Matrix A A ℂ := 1 + Complex.I • Y
  let K : Matrix A A ℂ := 1 - Complex.I • Y
  let R := L⁻¹
  have hKL : K * L = 1 + Y * Y := by
    dsimp only [K,L]
    simp only [sub_mul, mul_add, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hLK : L * K = 1 + Y * Y := by
    dsimp only [K,L]
    simp only [mul_sub, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hPos : (1 + Y * Y).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by simpa only [hY] using Matrix.posSemidef_conjTranspose_mul_self Y)
  have hL : IsUnit L := by
    have hu : IsUnit (K * L) := by rw [hKL]; exact hPos.isUnit
    exact isUnit_of_mul_isUnit_right hu
  have hLR : L * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hRsplit : R + Complex.I • (Y * R) = 1 := by
    simpa [L, add_mul, Matrix.smul_mul] using hLR
  have hAdj : Lᴴ = K := by
    simp [L, K, hY, Matrix.conjTranspose_smul, sub_eq_add_neg, neg_smul]
  have hRR : Rᴴ * R = (1 + Y * Y)⁻¹ := by
    have hRL : R * L = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det L).mp hL)
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hLK, Matrix.mul_assoc L, ← Matrix.mul_assoc K,
      ← hAdj, ← Matrix.conjTranspose_mul, hRL, Matrix.conjTranspose_one, one_mul, hLR]
  refine ⟨hLR,hRR,?_⟩
  change K * R = (2 : ℂ) • R - 1
  rw [← hRsplit]
  simp only [K, sub_mul, one_mul, Matrix.smul_mul]
  module

private theorem weightedHistoryGram {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (M N : Matrix A A ℂ) (X : Matrix A B ℂ)
    (R : Matrix B B ℂ) (w : ℂ) (hM : Mᴴ = M) (hM2 : M * M = 1)
    (hComm : N * M = M * N) (hX : Xᴴ * (1 + N) * X = w • (1 : Matrix B B ℂ)) :
    let F := (1 + Complex.I • M) * X * R
    Fᴴ * (1 + N) * F = (2 * w) • (Rᴴ * R) := by
  let L : Matrix A A ℂ := 1 + Complex.I • M
  let F := L * X * R
  change Fᴴ * (1 + N) * F = _
  have hLL : Lᴴ * L = (2 : ℂ) • (1 : Matrix A A ℂ) := by
    simp only [L, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hM, RCLike.star_def, Complex.conj_I, add_mul, mul_add, mul_one, one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      neg_smul, hM2]
    module
  have hMove : (1 + N) * L = L * (1 + N) := by
    simp only [L, add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, hComm]
    abel
  have hCenter : Lᴴ * ((1 + N) * L) = (2 : ℂ) • (1 + N) := by
    rw [hMove, ← mul_assoc, hLL, Matrix.smul_mul, one_mul]
  have hc : Xᴴ * (Lᴴ * ((1 + N) * L)) * X = (2 * w) • (1 : Matrix B B ℂ) := by
    rw [hCenter, Matrix.mul_smul, Matrix.smul_mul, hX, smul_smul]
  calc
    _ = Rᴴ * (Xᴴ * (Lᴴ * ((1 + N) * L)) * X) * R := by
      simp only [F, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hc, Matrix.mul_smul, Matrix.smul_mul, mul_one]

private theorem feedbackPrepared {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (M : Matrix A A ℂ) (U : Matrix A A ℂ) (J : Matrix A B ℂ) (Y : Matrix B B ℂ)
    (hUU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1) (hMM : M * M = 1)
    (hComp : (U * J)ᴴ * M * (U * J) = Y)
    (hY : Yᴴ = Y) :
    let R : Matrix B B ℂ := (1 + Complex.I • Y)⁻¹
    let X : Matrix A B ℂ := U * J
    let F : Matrix A B ℂ := (1 + Complex.I • M) * X * R
    let F₀ : Matrix A B ℂ := Uᴴ * F
    Jᴴ * F₀ = (1 : Matrix B B ℂ) ∧
      (Complex.I • (1 - (2 : ℂ) • (J * Jᴴ))) * (Uᴴ * (M * F)) =
        F₀ + J * (cayley Y - 1) := by
  dsimp only
  let R : Matrix B B ℂ := (1 + Complex.I • Y)⁻¹
  let X := U * J
  let F := (1 + Complex.I • M) * X * R
  let F₀ := Uᴴ * F
  have hSame : Uᴴ * X = J := by
    unfold X
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hComp₀ : Jᴴ * (Uᴴ * (M * X)) = Y := by
    simpa only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hComp
  have hSplit₀ : F₀ = (J + Complex.I • (Uᴴ * (M * X))) * R := by
    dsimp only [F₀, F]
    rw [← Matrix.mul_assoc (Uᴴ)]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, hSame]
  obtain ⟨hLR, _, hV⟩ := cayley_inverse Y hY
  have hFront : Jᴴ * F₀ = 1 := by
    rw [hSplit₀, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, hJ, hComp₀]
    exact hLR
  refine ⟨hFront, ?_⟩
  have hMmove : M * (1 + Complex.I • M) = M + Complex.I • 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hMM]
  have hMF : M * F = (M + Complex.I • 1) * X * R := by
    unfold F
    rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc M, hMmove]
  have hML : Uᴴ * ((M + Complex.I • 1) * X) = Uᴴ * (M * X) + Complex.I • J := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, hSame]
  have hPhase : Complex.I • (Uᴴ * (M * F)) = F₀ - (2 : ℂ) • (J * R) := by
    rw [hSplit₀, hMF, ← Matrix.mul_assoc (Uᴴ), hML]
    simp only [Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    module
  have hP0 : (J * Jᴴ) * F₀ = J := by rw [Matrix.mul_assoc, hFront, Matrix.mul_one]
  have hPJ : (J * Jᴴ) * (J * R) = J * R := by
    rw [Matrix.mul_assoc J, ← Matrix.mul_assoc (Jᴴ), hJ, Matrix.one_mul]
  calc
    _ = (1 - (2 : ℂ) • (J * Jᴴ)) * (Complex.I • (Uᴴ * (M * F))) := by
      rw [Matrix.smul_mul, Matrix.mul_smul]
    _ = _ := by
      rw [hPhase, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.mul_smul, hP0, hPJ, hV]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
      module

private theorem fromRowsGram {A B C : Type} [Fintype A] [Fintype B]
    (M : Matrix A C ℂ) (N : Matrix B C ℂ) :
    (Matrix.fromRows M N)ᴴ * Matrix.fromRows M N = Mᴴ * M + Nᴴ * N := by
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]

set_option maxHeartbeats 1300000 in
theorem solution
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r)
    (q : Ix → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ)
    (hUp0 : ∀ j, Up j i0 = (Real.sqrt (q j) : ℂ))
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Hm : Ix → Matrix Sys Sys ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ)
    (hHm : ∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (Hm j)) :
    let Y : Matrix Sys Sys ℂ := ∑ j, (q j : ℂ) • Hm j
    let S := cayleySplit D i0 sig0 Up P
    ∃ Γ, IsTransducer S (cayley Y) Γ ∧
      Γᴴ * Γ = ((2 * (1 + ∑ j, q j * D.C j) : ℝ) : ℂ) • (1 + Y * Y)⁻¹ - 1 := by
  dsimp only
  letI : DecidableEq (CayRest (Sys := Sys) i0 sig0) :=
    inferInstanceAs (DecidableEq {x : Ix × (Sig × Sys) // ¬ (x.1 = i0 ∧ x.2.1 = sig0)})
  let A := Ix × (Sig × Sys)
  let K := D.SelIdx × (Sig × Sys)
  let J : Matrix A Sys ℂ := insertPublic i0 sig0
  let U : Matrix A A ℂ := Up ⊗ₖ (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)
  let X := U * J
  let M : Matrix A A ℂ := ixBlocks (fun j => D.U P j)
  let N : Matrix A A ℂ := Matrix.diagonal (fun x : A => (D.C x.1 : ℂ))
  let Y : Matrix Sys Sys ℂ := ∑ j, (q j : ℂ) • Hm j
  let R : Matrix Sys Sys ℂ := (1 + Complex.I • Y)⁻¹
  let w : ℝ := ∑ j, q j * D.C j
  have hMh (j : Ix) : (D.U P j)ᴴ = D.U P j := (hHm j).2.1
  have hMsq (j : Ix) : D.U P j * D.U P j = 1 := by
    have hh : D.U P j * (D.U P j)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hHm j).1
    rwa [hMh] at hh
  have hM : Mᴴ = M := by
    unfold M
    rw [ixBlocks_star]
    simp only [hMh]
  have hMM : M * M = 1 := by
    unfold M
    rw [ixBlocks_mul]
    simp only [hMsq, ixBlocks_one]
  have hUr : U * Uᴴ = 1 := by
    have hu : Up * Upᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUp
    unfold U
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hu, mul_one, Matrix.one_kronecker_one]
  have hUl : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hUr)
  have hJ : Jᴴ * J = 1 := insertPublic_gram i0 sig0
  have hN : N = ixBlocks (fun j => (D.C j : ℂ) • (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) := by
    ext ⟨j,x⟩ ⟨l,y⟩
    by_cases h : j = l
    · subst l
      by_cases hxy : x = y
      · subst y
        simp [N, ixBlocks_entry]
      · have hh : (j,x) ≠ (j,y) := fun he => hxy (congrArg Prod.snd he)
        simp [N, ixBlocks_entry, Matrix.diagonal_apply, Matrix.one_apply, hxy, hh]
    · have hh : (j,x) ≠ (l,y) := fun he => h (congrArg Prod.fst he)
      simp [N, ixBlocks_entry, Matrix.diagonal_apply, h, hh]
  have hNM : N * M = M * N := by
    rw [hN]
    unfold M
    rw [ixBlocks_mul, ixBlocks_mul]
    congr 1
    funext j
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hYcomp : Xᴴ * M * X = Y := by
    have hc := preparedCompression (Sys := Sys) Up i0 sig0 q hq hUp0 (fun j => D.U P j)
    simpa only [X, U, J, M, Y, fun j => (hHm j).2.2] using hc
  have hXgram : Xᴴ * X = 1 := by
    unfold X
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (Jᴴ), ← Matrix.mul_assoc (Uᴴ), hUl, Matrix.one_mul, hJ]
  have hNcomp : Xᴴ * (1 + N) * X = ((1 + w : ℝ) : ℂ) • (1 : Matrix Sys Sys ℂ) := by
    have hc := preparedCompression (Sys := Sys) Up i0 sig0 q hq hUp0
      (fun j => (D.C j : ℂ) • (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ))
    have hb (j : Ix) : blockOf ((D.C j : ℂ) • (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) sig0 =
        (D.C j : ℂ) • (1 : Matrix Sys Sys ℂ) := by
      ext a b
      simp [blockOf, Matrix.one_apply]
    have hn' : Xᴴ * N * X = (w : ℂ) • (1 : Matrix Sys Sys ℂ) := by
      rw [hN]
      change _ = _
      rw [show Xᴴ * ixBlocks (fun j => (D.C j : ℂ) • (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) * X =
          ∑ j, (q j : ℂ) • blockOf ((D.C j : ℂ) • (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) sig0 from hc]
      simp_rw [hb, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Finset.sum_smul]
      simp [w]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hXgram, hn']
    push_cast
    rw [add_smul, one_smul]
  have hHermH (j : Ix) : (Hm j)ᴴ = Hm j := by
    rw [← (hHm j).2.2]
    ext a b
    exact congrFun (congrFun (hHm j).2.1 (sig0, a)) (sig0, b)
  have hY : Yᴴ = Y := by
    simp [Y, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hHermH]
  obtain ⟨Γ₀, hClock, hClockGram⟩ := selectedClockCatalystGraph D P hP
  let F := (1 + Complex.I • M) * X * R
  let F₀ := Uᴴ * F
  let F₁ := Γ₀ * F
  let V := cayley Y
  let I₀ := Matrix.fromRows F₀ F₁
  let O₀ := Matrix.fromRows (F₀ + J * (V - 1)) F₁
  have hFeedback := feedbackPrepared M U J Y hUl hJ hMM hYcomp hY
  have hFront : Jᴴ * F₀ = 1 := hFeedback.1
  have hPhi :
      (Complex.I • (1 - (2 : ℂ) • (J * Jᴴ))) * (Uᴴ * (M * F)) = F₀ + J * (V - 1) :=
    hFeedback.2
  have hInit : bigUp D Up * I₀ = Matrix.fromRows F F₁ := by
    change Matrix.fromBlocks U 0 0 (1 : Matrix K K ℂ) * Matrix.fromRows (Uᴴ * F) F₁ = _
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul,
      add_zero, zero_add, ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
  have hRun : selectTransducer D P * Matrix.fromRows F F₁ = Matrix.fromRows (M * F) F₁ := by
    change selectTransducer D P * Matrix.fromRows F (Γ₀ * F) = Matrix.fromRows (M * F) (Γ₀ * F)
    -- Use the clock graph equation on each column of the prepared input.
    change selectTransducer D P * Matrix.fromRows (1 : Matrix A A ℂ) Γ₀ =
      Matrix.fromRows M Γ₀ at hClock
    have hh := congrArg (fun T => T * F) hClock
    simpa only [Matrix.mul_assoc, Matrix.fromRows_mul, Matrix.one_mul] using hh
  have hRotate :
      (bigUp D Up)ᴴ * Matrix.fromRows (M * F) F₁ =
        Matrix.fromRows (Uᴴ * (M * F)) F₁ := by
    change (Matrix.fromBlocks U (0 : Matrix A K ℂ) (0 : Matrix K A ℂ) (1 : Matrix K K ℂ))ᴴ *
      Matrix.fromRows (M * F) F₁ = Matrix.fromRows (Uᴴ * (M * F)) F₁
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_mul_fromRows]
  have hPhase :
      phaseOp D i0 sig0 * Matrix.fromRows (Uᴴ * (M * F)) F₁ = O₀ := by
    unfold phaseOp
    have hProj := insertPublic_proj (Sys := Sys) i0 sig0
    change J * Jᴴ = _ at hProj
    rw [← hProj, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add, hPhi]
  have hGraph : cayleyS D i0 sig0 Up P * I₀ = O₀ := by
    unfold cayleyS
    simp only [Matrix.mul_assoc]
    rw [hInit, hRun, hRotate, hPhase]
  let e := (cayleyEquiv D i0 sig0).symm
  let I' := I₀.submatrix e id
  let O' := O₀.submatrix e id
  let Γ := I'.submatrix Sum.inr id
  have hI : I' = Matrix.fromRows (1 : Matrix Sys Sys ℂ) Γ := by
    have hp : F₀.submatrix (fun a => (i0, sig0, a)) id = 1 :=
      (extractPublic i0 sig0 F₀).symm.trans hFront
    ext a b
    cases a with
    | inl a => exact congrFun (congrFun hp a) b
    | inr a => rfl
  have hO : O' = Matrix.fromRows V Γ := by
    have hp : F₀.submatrix (fun a => (i0, sig0, a)) id = 1 :=
      (extractPublic i0 sig0 F₀).symm.trans hFront
    ext a b
    cases a with
    | inl a =>
      change F₀ (i0, sig0, a) b + ((J * (V - 1)) : Matrix A Sys ℂ) (i0, sig0, a) b = V a b
      have hh := congrFun (congrFun hp a) b
      change F₀ (i0, sig0, a) b = (1 : Matrix Sys Sys ℂ) a b at hh
      rw [hh, Matrix.mul_apply]
      simp [J, insertPublic, ite_mul, Finset.sum_ite_eq', Matrix.sub_apply]
    | inr a =>
      cases a with
      | inl a =>
        change F₀ a.val b + ((J * (V - 1)) : Matrix A Sys ℂ) a.val b = F₀ a.val b
        have ha (z : Sys) : a.val ≠ (i0, sig0, z) := by
          intro h
          exact a.property (by simp [h])
        simp [Matrix.mul_apply, J, insertPublic, ha]
      | inr a => rfl
  have hTransport : cayleySplit D i0 sig0 Up P * I' = O' := by
    change (cayleyS D i0 sig0 Up P).submatrix e e * I₀.submatrix e id = O₀.submatrix e id
    rw [Matrix.submatrix_mul_equiv, hGraph]
  obtain ⟨W₀,W₁,hW₀,hW₁,hSand⟩ := cayleySelectSandwich i0 sig0 D Up hUp
  have hUnit : cayleySplit D i0 sig0 Up P ∈ Matrix.unitaryGroup _ ℂ := by
    change (cayleyS D i0 sig0 Up P).submatrix e e ∈ Matrix.unitaryGroup _ ℂ
    apply unitaryReindexCayley _ _ e
    rw [hSand]
    exact (Matrix.unitaryGroup _ ℂ).mul_mem
      ((Matrix.unitaryGroup _ ℂ).mul_mem hW₁ (diagonalPathsUnitary _ (selectUnitary D P hP))) hW₀
  refine ⟨Γ, ⟨hUnit, ?_⟩, ?_⟩
  · rw [← hI, ← hO]
    exact hTransport
  have hF₀ : F₀ᴴ * F₀ = Fᴴ * F := by
    unfold F₀
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (Fᴴ), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
  have hF₁ : F₁ᴴ * F₁ = Fᴴ * N * F := by
    unfold F₁
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (Fᴴ),
      hClockGram]
  have hIgram : I'ᴴ * I' = I₀ᴴ * I₀ := by
    change (I₀.submatrix e id)ᴴ * I₀.submatrix e id = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hTotal : (1 : Matrix Sys Sys ℂ) + Γᴴ * Γ = ((2 * (1 + w) : ℝ) : ℂ) • (1 + Y * Y)⁻¹ := by
    calc
      _ = I'ᴴ * I' := by rw [hI, fromRowsGram, Matrix.conjTranspose_one, one_mul]
      _ = Fᴴ * F + Fᴴ * N * F := by
        rw [hIgram]
        unfold I₀
        rw [fromRowsGram, hF₀, hF₁]
      _ = Fᴴ * (1 + N) * F := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      _ = (2 * ((1 + w : ℝ) : ℂ)) • (Rᴴ * R) :=
        weightedHistoryGram M N X R _ hM hMM hNM hNcomp
      _ = _ := by
        have hRgram : Rᴴ * R = (1 + Y * Y)⁻¹ := (cayley_inverse Y hY).2.1
        rw [hRgram]
        push_cast
        rfl
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hTotal)
