-- Prove2me | solution 1 for SelfTestG5.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:56:19.753098+00:00
-- url     : https://prove2.me/submissions/387d15a5-85d7-492d-ba18-844cc5a88f1e

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_46.hex_47.Def_SelfTestG5_Support
import Theorems.hex_16.hex_f9.Thm_SelfTestG5_lemma_C_1
import Theorems.hex_4e.hex_90.Thm_SelfTestG5_lemma_C_2

open Matrix
open scoped Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace W59C2

open SelfTestG5

section Ops

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem aliceOp_apply (X : Matrix ιA ιA ℂ) (v : (ιA × ιB) × ιE → ℂ) (p : ιA) (q : ιB) (e : ιE) :
    ((aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) *ᵥ v) ((p, q), e) =
      ∑ p', X p p' * v ((p', q), e) := by
  simp only [aliceOp, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem bobOp_apply (Y : Matrix ιB ιB ℂ) (v : (ιA × ιB) × ιE → ℂ) (p : ιA) (q : ιB) (e : ιE) :
    ((bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) *ᵥ v) ((p, q), e) =
      ∑ q', Y q q' * v ((p, q'), e) := by
  simp only [bobOp, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, one_mul]

theorem aliceOp_mul (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X * X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) =
      aliceOp X * aliceOp X' := by
  unfold aliceOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

theorem bobOp_mul (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y * Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y * bobOp Y' := by
  unfold bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

theorem aliceOp_bobOp (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * bobOp Y = jointOp X Y := by
  unfold aliceOp bobOp jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul]

theorem bobOp_aliceOp (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * aliceOp X = jointOp X Y := by
  unfold aliceOp bobOp jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul]

theorem aliceOp_add (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X + X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = aliceOp X + aliceOp X' := by
  unfold aliceOp; rw [add_kronecker, add_kronecker]

theorem bobOp_add (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y + Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y + bobOp Y' := by
  unfold bobOp; rw [kronecker_add, add_kronecker]

theorem aliceOp_one :
    (aliceOp (1 : Matrix ιA ιA ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = 1 := by
  unfold aliceOp; rw [one_kronecker_one, one_kronecker_one]

theorem bobOp_one :
    (bobOp (1 : Matrix ιB ιB ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = 1 := by
  unfold bobOp; rw [one_kronecker_one, one_kronecker_one]

theorem aliceOp_sub (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X - X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = aliceOp X - aliceOp X' := by
  rw [eq_sub_iff_add_eq, ← aliceOp_add, sub_add_cancel]

theorem bobOp_sub (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y - Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y - bobOp Y' := by
  rw [eq_sub_iff_add_eq, ← bobOp_add, sub_add_cancel]

end Ops

/-- The transpose trick on `Σ_{i<4} |ii⟩η + ϕ`. -/
theorem transpose_trick {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (P : Matrix (Fin 5) (Fin 5) ℂ) (hP : Pᵀ = P) :
    (aliceOp (blockOf P) : Matrix _ _ ℂ) *ᵥ c3vec η ϕ = bobOp (blockOf P) *ᵥ c3vec η ϕ := by
  have hs : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun hP j) i; simpa [transpose_apply] using this
  funext ⟨⟨p, q⟩, e⟩
  rw [aliceOp_apply, bobOp_apply]
  rcases p with ⟨i, κ⟩ | l <;> rcases q with ⟨j, κ'⟩ | l'
  · simp only [blockOf, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, kroneckerMap_apply, submatrix_apply, one_apply, c3vec, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, ite_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel]
    rw [hs]
  · simp [blockOf, Fintype.sum_sum_type, c3vec]
  · simp [blockOf, Fintype.sum_sum_type, c3vec]
  · simp [blockOf, Fintype.sum_sum_type, c3vec, one_apply]

/-! ### Integer data of the game (as in Corollary 2.5) -/

/-- Table 1 (unnormalized) with integer entries. -/
def aZ : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![1, -1, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 1], ![1, 0, -1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 1, 0]],
    ![![0, 1, -1, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, -1], ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 0]],
    ![![1, 0, 0, -1, 0], ![1, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]]

/-- Table 2 (unnormalized), scaled by two, with integer entries. -/
def bZ : Fin 3 → Fin 5 → Fin 5 → ℤ :=
  ![![![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2]],
    ![![-1, -1, -1, 1, 0], ![1, 1, -1, 1, 0], ![-1, 1, -1, -1, 2], ![-1, 1, -1, -1, -2],
      ![1, -1, -1, -1, 0]],
    ![![-1, 1, -1, 1, 0], ![1, 1, 1, 1, 0], ![1, 1, -1, -1, 2], ![1, 1, -1, -1, -2],
      ![-1, 1, 1, -1, 0]]]

def dZ : Fin 5 → ℤ := ![2, 2, 2, 2, 1]

def rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℤ := ∑ k, aZ x a k * dZ k * bZ y b k

def nAZ (x : Fin 4) (a : Fin 5) : ℤ := ∑ k, aZ x a k * aZ x a k
def nBZ (y : Fin 3) (b : Fin 5) : ℤ := ∑ k, bZ y b k * bZ y b k

theorem nAZ_pos : ∀ x a, 0 < nAZ x a := by decide
theorem nBZ_pos : ∀ y b, 0 < nBZ y b := by decide

theorem aliceRaw_eq (x : Fin 4) (a : Fin 5) : aliceRaw x a = fun k => (aZ x a k : ℝ) := by
  funext k
  fin_cases x <;> fin_cases a <;> fin_cases k <;> simp [aliceRaw, aZ, e5, Pi.single_apply]

theorem bobRaw_eq (y : Fin 3) (b : Fin 5) : bobRaw y b = fun k => (bZ y b k : ℝ) / 2 := by
  funext k
  fin_cases y <;> fin_cases b <;> fin_cases k <;>
    norm_num [bobRaw, bZ, e5, emb5, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv, Pi.single_apply, Fin.ext_iff]

theorem classical_finite :
    ∀ b0 b1 b2 : Fin 5, ∃ x : Fin 4, ∀ a : Fin 5,
      rawZ x 0 a b0 = 0 ∨ rawZ x 1 a b1 = 0 ∨ rawZ x 2 a b2 = 0 := by
  decide

theorem aliceRaw_dot (x : Fin 4) (a : Fin 5) :
    aliceRaw x a ⬝ᵥ aliceRaw x a = (nAZ x a : ℝ) := by
  rw [aliceRaw_eq]; simp [dotProduct, nAZ]

theorem bobRaw_dot (y : Fin 3) (b : Fin 5) :
    bobRaw y b ⬝ᵥ bobRaw y b = (nBZ y b : ℝ) / 4 := by
  rw [bobRaw_eq]; simp only [dotProduct, nBZ]; push_cast
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring

/-- The normalizing constant of `u_xa`. -/
noncomputable def cA (x : Fin 4) (a : Fin 5) : ℝ := (Real.sqrt (nAZ x a : ℝ))⁻¹
/-- The normalizing constant of `v_yb` (relative to the doubled integer vector). -/
noncomputable def cB (y : Fin 3) (b : Fin 5) : ℝ := (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2

theorem u_eq (x : Fin 4) (a : Fin 5) : u x a = fun k => cA x a * (aZ x a k : ℝ) := by
  funext k
  have h1 := aliceRaw_dot x a
  unfold u SelfTestG5.normalize
  rw [h1, aliceRaw_eq]
  rfl

theorem v_eq (y : Fin 3) (b : Fin 5) : v y b = fun k => cB y b * (bZ y b k : ℝ) := by
  funext k
  have h1 := bobRaw_dot y b
  unfold v SelfTestG5.normalize
  rw [h1, bobRaw_eq]
  simp only [Pi.smul_apply, smul_eq_mul, cB]
  ring

theorem cA_ne (x : Fin 4) (a : Fin 5) : cA x a ≠ 0 := by
  unfold cA
  have := nAZ_pos x a
  have h : (0 : ℝ) < nAZ x a := by exact_mod_cast this
  positivity

theorem cB_ne (y : Fin 3) (b : Fin 5) : cB y b ≠ 0 := by
  unfold cB
  have := nBZ_pos y b
  have h : (0 : ℝ) < nBZ y b := by exact_mod_cast this
  have h4 : (0 : ℝ) < (nBZ y b : ℝ) / 4 := by positivity
  positivity

theorem wip_rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = cA x a * cB y b * (rawZ x y a b : ℝ) := by
  unfold wip Dmat rawZ
  rw [u_eq, v_eq]
  simp only [dotProduct, mulVec_diagonal]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have : ((![2, 2, 2, 2, 1] : Fin 5 → ℝ) k) = (dZ k : ℝ) := by
    fin_cases k <;> simp [dZ]
  rw [this]; ring

theorem win_iff (x : Fin 4) (y : Fin 3) (a b : Fin 5) : win x y a b ↔ rawZ x y a b ≠ 0 := by
  unfold win
  rw [wip_rawZ]
  have h1 := cA_ne x a
  have h2 := cB_ne y b
  constructor
  · intro h hz; apply h; rw [hz]; simp
  · intro h; have : (rawZ x y a b : ℝ) ≠ 0 := by exact_mod_cast h
    exact mul_ne_zero (mul_ne_zero h1 h2) this

/-- `2 / ‖a‖²` for Alice's integer vectors. -/
def mAZ : Fin 4 → Fin 5 → ℤ := ![![1, 1, 1, 1, 2], ![2, 1, 1, 1, 1], ![1, 1, 1, 1, 2], ![1, 1, 1, 1, 2]]
/-- `8 / ‖2b‖²` for Bob's doubled integer vectors. -/
def mBZ : Fin 3 → Fin 5 → ℤ := ![![2, 2, 2, 2, 2], ![2, 2, 1, 1, 2], ![2, 2, 1, 1, 2]]

theorem mAZ_mul : ∀ x a, mAZ x a * nAZ x a = 2 := by decide

theorem aZ_orth : ∀ x : Fin 4, ∀ i j : Fin 5,
    ∑ a, aZ x a i * aZ x a j * mAZ x a = if i = j then 2 else 0 := by decide
theorem bZ_orth : ∀ y : Fin 3, ∀ i j : Fin 5,
    ∑ b, bZ y b i * bZ y b j * mBZ y b = if i = j then 8 else 0 := by decide

theorem cA_sq (x : Fin 4) (a : Fin 5) : cA x a * cA x a = (mAZ x a : ℝ) / 2 := by
  have h := mAZ_mul x a
  have hn : (0 : ℝ) ≤ nAZ x a := by
    have : (0 : ℤ) ≤ nAZ x a := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    exact_mod_cast this
  have hr : (mAZ x a : ℝ) * nAZ x a = 2 := by exact_mod_cast h
  have hne : (nAZ x a : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cA
  rw [← mul_inv, Real.mul_self_sqrt hn]
  field_simp
  linarith


theorem lose {x : Fin 4} {y : Fin 3} {a b : Fin 5} (h : rawZ x y a b = 0) : ¬ win x y a b := by
  rw [win_iff]; exact fun h' => h' h

/-- `A⋆_xa` as half an integer matrix. -/
def AIm (x : Fin 4) (a : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => aZ x a i * aZ x a j * mAZ x a

theorem Astar_int (x : Fin 4) (a : Fin 5) :
    Astar x a = (1 / 2 : ℂ) • (AIm x a).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar, map_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, AIm, of_apply]
  rw [u_eq]
  have h := cA_sq x a
  have : cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j) = (mAZ x a : ℝ) / 2 * (aZ x a i * aZ x a j) := by
    rw [← h]; ring
  simp only []
  rw [this]
  push_cast
  ring

theorem Astar_symm (x : Fin 4) (a : Fin 5) : (Astar x a)ᵀ = Astar x a := by
  ext i j; simp [Astar, vecMulVec_apply, mul_comm]
theorem u_orth (x : Fin 4) (i j : Fin 5) :
    ∑ a, u x a i * u x a j = if i = j then 1 else 0 := by
  have h : ∀ a, u x a i * u x a j = ((aZ x a i * aZ x a j * mAZ x a : ℤ) : ℝ) / 2 := by
    intro a
    rw [u_eq]
    push_cast
    have := cA_sq x a
    calc cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j)
        = (cA x a * cA x a) * (aZ x a i * aZ x a j) := by ring
      _ = _ := by rw [this]; ring
  simp only [h]
  rw [← Finset.sum_div]
  rw [← Int.cast_sum, aZ_orth]
  split_ifs <;> norm_num

theorem Astar_sum (x : Fin 4) : ∑ a, Astar x a = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Astar, map_apply, vecMulVec_apply]
  rw [← Complex.ofReal_sum, u_orth, one_apply]
  split_ifs <;> simp


/-! ### `blockOf` algebra -/

theorem blockOf_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X Y Z : Matrix (Fin 5) (Fin 5) ℂ)
    (h4 : X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc =
      Z.submatrix Fin.castSucc Fin.castSucc) (h44 : X 4 4 * Y 4 4 = Z 4 4) :
    (blockOf X : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) * blockOf Y = blockOf Z := by
  unfold blockOf
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← mul_kronecker_mul, h4, Matrix.one_mul, smul_mul_smul_comm, Matrix.one_mul, h44]

theorem blockOf_add {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    (blockOf (X + Y) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = blockOf X + blockOf Y := by
  ext p q
  rcases p with ⟨i, κ1⟩ | l <;> rcases q with ⟨j, κ2⟩ | l' <;>
    simp [blockOf, add_mul, add_smul]

theorem blockOf_one {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    (blockOf (1 : Matrix (Fin 5) (Fin 5) ℂ) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  ext p q
  rcases p with ⟨i, κ1⟩ | l <;> rcases q with ⟨j, κ2⟩ | l' <;>
    simp [blockOf, one_apply, Fin.castSucc_inj, Prod.ext_iff, ite_and] <;> split_ifs <;> simp_all

theorem blockOf_conjTranspose {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
    (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Xᴴ = X) :
    (blockOf X : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ)ᴴ = blockOf X := by
  unfold blockOf
  rw [fromBlocks_conjTranspose]
  have h44 : star (X 4 4) = X 4 4 := by
    have := congrFun (congrFun hX 4) 4; simpa [conjTranspose_apply] using this
  have hsub : (X.submatrix Fin.castSucc Fin.castSucc)ᴴ = X.submatrix Fin.castSucc Fin.castSucc := by
    rw [conjTranspose_submatrix, hX]
  simp only [conjTranspose_zero, conjTranspose_kronecker, hsub, conjTranspose_one,
    conjTranspose_smul, h44]

theorem coordProj_eq {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (i : Fin 5) :
    (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) =
      blockOf (Matrix.single i i (1 : ℂ)) := rfl

theorem sum_coordProj {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    ∑ i : Fin 5, (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  simp only [coordProj_eq]
  rw [Fin.sum_univ_five, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_one]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem coordProj_herm {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (i : Fin 5) :
    (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ)ᴴ = coordProj i := by
  rw [coordProj_eq, blockOf_conjTranspose]
  rw [conjTranspose_single, star_one]

theorem sum_blockOf_Astar {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (x : Fin 4) :
    ∑ a : Fin 5, (blockOf (Astar x a) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  rw [Fin.sum_univ_five, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_one]
  congr 1
  rw [← Astar_sum x, Fin.sum_univ_five]

/-! ### The coordinate-level hypotheses -/

/-- The coordinate space `(ℂ⁴ ⊗ K) ⊕ L`. -/
abbrev XS (k l : ℕ) := (Fin 4 × Fin k) ⊕ Fin l

/-- Everything the proof of Lemma C.2 uses, in the coordinates of Lemma C.1. -/
structure CoordHyp {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ)
    (Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : Prop where
  zero : ∀ x y a b, ¬ win x y a b →
    (jointOp (At x a) (Bt y b) : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0
  faithA : ∀ X : Matrix (XS kA lA) (XS kA lA) ℂ,
    (aliceOp X : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0 → X = 0
  faithB : ∀ Y : Matrix (XS kB lB) (XS kB lB) ℂ,
    (bobOp Y : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0 → Y = 0
  sumA : ∀ x, ∑ a, At x a = 1
  sumB : ∀ y, ∑ b, Bt y b = 1
  herA : ∀ x a, (At x a)ᴴ = At x a
  herB : ∀ y b, (Bt y b)ᴴ = Bt y b
  knownA : ∀ x a, (x.val ≤ 1 ∨ a.val ≤ 1) → At x a = blockOf (Astar x a)
  knownB : ∀ i, Bt 0 i = coordProj i

section UseHyp

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

/-- Alice's effects against Bob's labels. -/
theorem GA (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b : Fin 5) (hl : ¬ win x 0 a b) :
    At x a * coordProj b = 0 := by
  apply H.faithA
  rw [aliceOp_mul, ← mulVec_mulVec, coordProj_eq,
    transpose_trick η ϕ _ (by rw [transpose_single]), mulVec_mulVec, aliceOp_bobOp,
    ← coordProj_eq, ← H.knownB]
  exact H.zero x 0 a b hl

/-- Bob's effects against Alice's known effects. -/
theorem GB (H : CoordHyp At Bt η ϕ) (x : Fin 4) (y : Fin 3) (a b : Fin 5)
    (hk : x.val ≤ 1 ∨ a.val ≤ 1) (hl : ¬ win x y a b) :
    Bt y b * blockOf (Astar x a) = 0 := by
  apply H.faithB
  rw [bobOp_mul, ← mulVec_mulVec, ← transpose_trick η ϕ (Astar x a) (Astar_symm x a),
    mulVec_mulVec, bobOp_aliceOp, ← H.knownA x a hk]
  exact H.zero x y a b hl

/-- A pair of effects supported in `Π` whose other effects are orthogonal to `Π` sums to `Π`. -/
theorem pair_sum {n : Type} [Fintype n] [DecidableEq n] (E : Fin 5 → Matrix n n ℂ) (Pp : Matrix n n ℂ)
    (s1 s2 : Fin 5) (hne : s1 ≠ s2) (hsum : ∑ t, E t = 1) (hE : ∀ t, (E t)ᴴ = E t) (hPp : Ppᴴ = Pp)
    (h1 : E s1 * Pp = E s1) (h2 : E s2 * Pp = E s2) (h0 : ∀ t, t ≠ s1 → t ≠ s2 → E t * Pp = 0) :
    E s1 + E s2 = Pp := by
  have : (∑ t, E t) * Pp = E s1 + E s2 := by
    rw [Finset.sum_mul, Fintype.sum_eq_add s1 s2 hne (fun t ht => h0 t ht.1 ht.2), h1, h2]
  rw [hsum, Matrix.one_mul] at this
  rw [this]

end UseHyp

/-! ### Numerical matrices for Bob's pair supports -/

def hZ : Fin 5 → ℤ := ![-1, 1, -1, -1, 0]
def kZ : Fin 5 → ℤ := ![1, 1, -1, -1, 0]
def HZ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => hZ i * hZ j + if i = 4 ∧ j = 4 then 4 else 0
def KZ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => kZ i * kZ j + if i = 4 ∧ j = 4 then 4 else 0

/-- `hhᵀ + e₄e₄ᵀ`. -/
noncomputable def HH : Matrix (Fin 5) (Fin 5) ℂ := (1 / 4 : ℂ) • HZ.map (Int.cast : ℤ → ℂ)
/-- `kkᵀ + e₄e₄ᵀ`. -/
noncomputable def KK : Matrix (Fin 5) (Fin 5) ℂ := (1 / 4 : ℂ) • KZ.map (Int.cast : ℤ → ℂ)

theorem numeric_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc =
      Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : Xi 4 4 * Yi 4 4 = Zi 4 4) :
    (blockOf ((1 / 2 : ℂ) • Xi.map (Int.cast : ℤ → ℂ)) :
        Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf ((1 / 2 : ℂ) • Yi.map (Int.cast : ℤ → ℂ)) =
      blockOf ((1 / 4 : ℂ) • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by exact_mod_cast this
    push_cast at hc
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((Xi 4 4 * Yi 4 4 : ℤ) : ℂ) = (Zi 4 4 : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← hc]; ring

theorem sum3_int (x : Fin 4) (a b c : Fin 5) :
    Astar x a + Astar x b + Astar x c =
      (1 / 2 : ℂ) • (AIm x a + AIm x b + AIm x c).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar_int, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  push_cast; ring

theorem PW_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (blockOf (Astar 0 0 + Astar 0 3 + Astar 0 4) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 1 0 + Astar 1 2 + Astar 1 3) = blockOf HH ∧
    (blockOf (Astar 1 0 + Astar 1 2 + Astar 1 3) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 0 0 + Astar 0 3 + Astar 0 4) = blockOf HH := by
  rw [sum3_int, sum3_int, HH]
  exact ⟨numeric_mul _ _ _ (by decide) (by decide), numeric_mul _ _ _ (by decide) (by decide)⟩

theorem QW_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (blockOf (Astar 0 1 + Astar 0 3 + Astar 0 4) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 1 0 + Astar 1 1 + Astar 1 3) = blockOf KK ∧
    (blockOf (Astar 1 0 + Astar 1 1 + Astar 1 3) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 0 1 + Astar 0 3 + Astar 0 4) = blockOf KK := by
  rw [sum3_int, sum3_int, KK]
  exact ⟨numeric_mul _ _ _ (by decide) (by decide), numeric_mul _ _ _ (by decide) (by decide)⟩

theorem HH_herm : HHᴴ = HH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [HH, HZ, hZ, conjTranspose_apply]

theorem KK_herm : KKᴴ = KK := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [KK, KZ, kZ, conjTranspose_apply]

section Pairs

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem alice_supp (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b1 b2 : Fin 5) (hne : b1 ≠ b2)
    (hz : ∀ b, b ≠ b1 → b ≠ b2 → rawZ x 0 a b = 0) :
    At x a * (coordProj b1 + coordProj b2) = At x a := by
  conv_rhs => rw [← Matrix.mul_one (At x a), ← sum_coordProj, Finset.mul_sum,
    Fintype.sum_eq_add b1 b2 hne (fun b hb => GA H x a b (lose (hz b hb.1 hb.2)))]
  rw [Matrix.mul_add]

theorem alice_orth (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b1 b2 : Fin 5)
    (hz : rawZ x 0 a b1 = 0 ∧ rawZ x 0 a b2 = 0) :
    At x a * (coordProj b1 + coordProj b2) = 0 := by
  rw [Matrix.mul_add, GA H x a b1 (lose hz.1), GA H x a b2 (lose hz.2), add_zero]

theorem bob_expand (H : CoordHyp At Bt η ϕ) (x : Fin 4) (y : Fin 3) (b : Fin 5) :
    Bt y b = ∑ a, Bt y b * blockOf (Astar x a) := by
  rw [← Finset.mul_sum, sum_blockOf_Astar, Matrix.mul_one]

theorem bob_supp (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 a3 : Fin 5) (hd : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3)
    (hl : ∀ a, a ≠ a1 → a ≠ a2 → a ≠ a3 → rawZ x y a b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2 + Astar x a3) = Bt y b := by
  rw [blockOf_add, blockOf_add, Matrix.mul_add, Matrix.mul_add]
  conv_rhs => rw [bob_expand H x y b]
  rw [← Finset.sum_subset (Finset.subset_univ {a1, a2, a3})]
  · rw [Finset.sum_insert (by simp [hd.1, hd.2.1]), Finset.sum_pair hd.2.2, add_assoc]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact GB H x y a b (Or.inl hx) (lose (hl a ha.1 ha.2.1 ha.2.2))

theorem bob_orth (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 a3 : Fin 5) (hl : rawZ x y a1 b = 0 ∧ rawZ x y a2 b = 0 ∧ rawZ x y a3 b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2 + Astar x a3) = 0 := by
  rw [blockOf_add, blockOf_add, Matrix.mul_add, Matrix.mul_add,
    GB H x y a1 b (Or.inl hx) (lose hl.1), GB H x y a2 b (Or.inl hx) (lose hl.2.1),
    GB H x y a3 b (Or.inl hx) (lose hl.2.2)]
  simp

theorem herm_cP2 (b1 b2 : Fin 5) :
    ((coordProj b1 + coordProj b2 : Matrix (XS kA lA) (XS kA lA) ℂ))ᴴ = coordProj b1 + coordProj b2 := by
  rw [conjTranspose_add, coordProj_herm, coordProj_herm]

/-- Alice's pair `{2,3}` at question two acts on `e₀K ⊕ L`. -/
theorem pairA2 (H : CoordHyp At Bt η ϕ) :
    (At 2 2 * (coordProj 0 + coordProj 4) = At 2 2) ∧ (At 2 3 * (coordProj 0 + coordProj 4) = At 2 3) ∧
    At 2 2 + At 2 3 = coordProj 0 + coordProj 4 := by
  have h2 := alice_supp H 2 2 0 4 (by decide) (by decide)
  have h3 := alice_supp H 2 3 0 4 (by decide) (by decide)
  refine ⟨h2, h3, pair_sum (At 2) _ 2 3 (by decide) (H.sumA 2) (H.herA 2) (herm_cP2 0 4) h2 h3 ?_⟩
  intro t h1 h2'
  apply alice_orth H
  revert t; decide

/-- Alice's pair `{2,3}` at question three acts on `e₂K ⊕ L`. -/
theorem pairA3 (H : CoordHyp At Bt η ϕ) :
    (At 3 2 * (coordProj 2 + coordProj 4) = At 3 2) ∧ (At 3 3 * (coordProj 2 + coordProj 4) = At 3 3) ∧
    At 3 2 + At 3 3 = coordProj 2 + coordProj 4 := by
  have h2 := alice_supp H 3 2 2 4 (by decide) (by decide)
  have h3 := alice_supp H 3 3 2 4 (by decide) (by decide)
  refine ⟨h2, h3, pair_sum (At 3) _ 2 3 (by decide) (H.sumA 3) (H.herA 3) (herm_cP2 2 4) h2 h3 ?_⟩
  intro t h1 h2'
  apply alice_orth H
  revert t; decide

/-- Bob's pair `{2,3}` at question one acts on `hK ⊕ L`. -/
theorem pairB1 (H : CoordHyp At Bt η ϕ) :
    (Bt 1 2 * blockOf HH = Bt 1 2) ∧ (Bt 1 3 * blockOf HH = Bt 1 3) ∧ Bt 1 2 + Bt 1 3 = blockOf HH := by
  have hs : ∀ b, (rawZ 0 1 1 b = 0 ∧ rawZ 0 1 2 b = 0 ∧ rawZ 1 1 1 b = 0 ∧ rawZ 1 1 4 b = 0) →
      Bt 1 b * blockOf HH = Bt 1 b := by
    intro b hb
    rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_supp H 0 (by decide) 1 b 0 3 4 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all),
      bob_supp H 1 (by decide) 1 b 0 2 3 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all)]
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  refine ⟨h2, h3, pair_sum (Bt 1) _ 2 3 (by decide) (H.sumB 1) (H.herB 1)
    (blockOf_conjTranspose _ HH_herm) h2 h3 ?_⟩
  intro t h1 h2'
  have ht : t = 0 ∨ t = 1 ∨ t = 4 := by clear hs h2 h3; revert t; decide
  rcases ht with rfl | rfl | rfl
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 1 0 0 3 4 (by decide), Matrix.zero_mul]
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 1 1 0 3 4 (by decide), Matrix.zero_mul]
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).2, ← Matrix.mul_assoc,
      bob_orth H 1 (by decide) 1 4 0 2 3 (by decide), Matrix.zero_mul]

/-- Bob's pair `{2,3}` at question two acts on `kK ⊕ L`. -/
theorem pairB2 (H : CoordHyp At Bt η ϕ) :
    (Bt 2 2 * blockOf KK = Bt 2 2) ∧ (Bt 2 3 * blockOf KK = Bt 2 3) ∧ Bt 2 2 + Bt 2 3 = blockOf KK := by
  have hs : ∀ b, (rawZ 0 2 0 b = 0 ∧ rawZ 0 2 2 b = 0 ∧ rawZ 1 2 2 b = 0 ∧ rawZ 1 2 4 b = 0) →
      Bt 2 b * blockOf KK = Bt 2 b := by
    intro b hb
    rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_supp H 0 (by decide) 2 b 1 3 4 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all),
      bob_supp H 1 (by decide) 2 b 0 1 3 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all)]
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  refine ⟨h2, h3, pair_sum (Bt 2) _ 2 3 (by decide) (H.sumB 2) (H.herB 2)
    (blockOf_conjTranspose _ KK_herm) h2 h3 ?_⟩
  intro t h1 h2'
  have ht : t = 0 ∨ t = 1 ∨ t = 4 := by clear hs h2 h3; revert t; decide
  rcases ht with rfl | rfl | rfl
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 2 0 1 3 4 (by decide), Matrix.zero_mul]
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).2, ← Matrix.mul_assoc,
      bob_orth H 1 (by decide) 2 1 0 1 3 (by decide), Matrix.zero_mul]
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 2 4 1 3 4 (by decide), Matrix.zero_mul]

end Pairs

/-! ### Pair coordinates and conditional vectors -/

section PairCoord

theorem kron3_apply {m m' n n' ιE : Type} [Fintype m'] [Fintype n'] [Fintype ιE] [DecidableEq ιE]
    (P : Matrix m m' ℂ) (Q : Matrix n n' ℂ) (v : (m' × n') × ιE → ℂ) (p : m) (q : n) (e : ιE) :
    (((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) ((p, q), e) =
      ∑ p', ∑ q', P p p' * Q q q' * v ((p', q'), e) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The conditional vector `c η ⊕ ϕ` on `(K_A ⊕ L_A) ⊗ (K_B ⊕ L_B) ⊗ H_E`. -/
def zvec {kA lA kB lB : ℕ} {ιE : Type} (c : ℂ) (η : (Fin kA × Fin kB) × ιE → ℂ)
    (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : ((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE → ℂ
  | ((Sum.inl p, Sum.inl q), e) => c * η ((p, q), e)
  | ((Sum.inr p, Sum.inr q), e) => ϕ ((p, q), e)
  | _ => 0

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem pc_star {k l : ℕ} (w : Fin 4 → ℝ) (r : Fin k ⊕ Fin l) (p : (Fin 4 × Fin k) ⊕ Fin l) :
    star (pairCoord (k := k) (l := l) w r p) = pairCoord (k := k) (l := l) w r p := by
  rcases r with a | l1 <;> rcases p with ⟨i, b⟩ | l2 <;> simp only [pairCoord, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
    one_apply, star_zero]
  · split_ifs <;> simp [Complex.conj_ofReal]
  · split_ifs <;> simp

theorem pairCoord_mul_conj {k l : ℕ} (w : Fin 4 → ℝ) (hw : ∑ i, w i * w i = 1) :
    pairCoord (k := k) (l := l) w * (pairCoord (k := k) (l := l) w)ᴴ = 1 := by
  ext r r'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases r with a | l1 <;> rcases r' with b | l2 <;>
    simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_one]
  case inl.inl =>
    by_cases h : a = b
    · subst h
      have : ∑ x : Fin 4, ((w x : ℂ) * (w x : ℂ)) = ((∑ i, w i * w i : ℝ) : ℂ) := by push_cast; rfl
      simp only [if_true, this, hw]; simp
    · simp [h, Ne.symm h]

theorem conj_pairCoord_mul {k l : ℕ} (w : Fin 4 → ℝ) :
    (pairCoord (k := k) (l := l) w)ᴴ * pairCoord (k := k) (l := l) w =
      Matrix.fromBlocks ((Matrix.of fun i j => ((w i * w j : ℝ) : ℂ)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        0 0 1 := by
  ext p p'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases p with ⟨i, a⟩ | l1 <;> rcases p' with ⟨j, b⟩ | l2 <;>
    simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, kroneckerMap_apply,
      mul_one]
  case inl.inl =>
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  case inr.inr =>
    by_cases h : l1 = l2
    · subst h; simp
    · simp [h, Ne.symm h]

theorem pcz (w v : Fin 4 → ℝ) (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    ((pairCoord (k := kA) (l := lA) w ⊗ₖ pairCoord (k := kB) (l := lB) v) ⊗ₖ
        (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (∑ i, ((w i * v i : ℝ) : ℂ)) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [kron3_apply]
  rcases p with a | l <;> rcases q with b | l'
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, mul_zero, c3vec, zvec,
      Finset.sum_const_zero, add_zero, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_ite_irrel]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    push_cast; ring
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

end PairCoord

section PairFacts

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem conj_pc_eq {k l : ℕ} (w : Fin 4 → ℝ) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (h4 : ∀ i j : Fin 4, X i.castSucc j.castSucc = ((w i * w j : ℝ) : ℂ)) (h44 : X 4 4 = 1) :
    (pairCoord (k := k) (l := l) w)ᴴ * pairCoord (k := k) (l := l) w = blockOf X := by
  rw [conj_pairCoord_mul]
  unfold blockOf
  rw [h44, one_smul]
  congr 2
  ext i j; simp [h4]

theorem unit_e40 : ∑ i, e4 0 i * e4 0 i = 1 := by simp [e4, Fin.sum_univ_four]
theorem unit_e42 : ∑ i, e4 2 i * e4 2 i = 1 := by simp [e4, Fin.sum_univ_four]
theorem unit_hv : ∑ i, hv i * hv i = 1 := by
  rw [Fin.sum_univ_four]
  show (-1 / 2 : ℝ) * (-1 / 2) + 1 / 2 * (1 / 2) + -1 / 2 * (-1 / 2) + -1 / 2 * (-1 / 2) = 1
  norm_num
theorem unit_kv : ∑ i, kv i * kv i = 1 := by
  rw [Fin.sum_univ_four]
  show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 2) + -1 / 2 * (-1 / 2) + -1 / 2 * (-1 / 2) = 1
  norm_num

theorem PiA2 {k l : ℕ} : (pairCoord (k := k) (l := l) (e4 0))ᴴ * pairCoord (k := k) (l := l) (e4 0) =
    coordProj 0 + coordProj 4 := by
  rw [coordProj_eq, coordProj_eq, ← blockOf_add]
  apply conj_pc_eq
  · intro i j; fin_cases i <;> fin_cases j <;> simp [e4, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.single_apply]

theorem PiA3 {k l : ℕ} : (pairCoord (k := k) (l := l) (e4 2))ᴴ * pairCoord (k := k) (l := l) (e4 2) =
    coordProj 2 + coordProj 4 := by
  rw [coordProj_eq, coordProj_eq, ← blockOf_add]
  apply conj_pc_eq
  · intro i j; fin_cases i <;> fin_cases j <;> simp [e4, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.single_apply]

theorem HZ_sub : ∀ i j : Fin 4, HZ i.castSucc j.castSucc = hZ i.castSucc * hZ j.castSucc := by decide
theorem KZ_sub : ∀ i j : Fin 4, KZ i.castSucc j.castSucc = kZ i.castSucc * kZ j.castSucc := by decide
theorem hv_hZ : ∀ i : Fin 4, (hv i : ℝ) = (hZ i.castSucc : ℝ) / 2 := by
  intro i; fin_cases i
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
theorem kv_kZ : ∀ i : Fin 4, (kv i : ℝ) = (kZ i.castSucc : ℝ) / 2 := by
  intro i; fin_cases i
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
theorem HZ44 : HZ 4 4 = 4 := by decide
theorem KZ44 : KZ 4 4 = 4 := by decide

theorem PiB1 {k l : ℕ} : (pairCoord (k := k) (l := l) hv)ᴴ * pairCoord (k := k) (l := l) hv = blockOf HH := by
  apply conj_pc_eq
  · intro i j
    simp only [HH, Matrix.smul_apply, map_apply, smul_eq_mul, HZ_sub, hv_hZ]
    push_cast; ring
  · simp only [HH, Matrix.smul_apply, map_apply, smul_eq_mul, HZ44]; norm_num

theorem PiB2 {k l : ℕ} : (pairCoord (k := k) (l := l) kv)ᴴ * pairCoord (k := k) (l := l) kv = blockOf KK := by
  apply conj_pc_eq
  · intro i j
    simp only [KK, Matrix.smul_apply, map_apply, smul_eq_mul, KZ_sub, kv_kZ]
    push_cast; ring
  · simp only [KK, Matrix.smul_apply, map_apply, smul_eq_mul, KZ44]; norm_num

end PairFacts

section ZFaith

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem omegaL_A (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ) (hc : c ≠ 0)
    (r : Fin kA ⊕ Fin lA) (j : Fin 4) (κ : Fin kB) (e : ιE) :
    (pairCoord (k := kA) (l := lA) (e4 0) *ᵥ fun p' => c3vec η ϕ ((p', Sum.inl (j, κ)), e)) r =
      (if j = 0 then c⁻¹ else 0) * zvec c η ϕ ((r, Sum.inl κ), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      c3vec, zvec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases j <;> simp [e4, hc]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]

theorem omegaR_A (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ)
    (r : Fin kA ⊕ Fin lA) (l' : Fin lB) (e : ιE) :
    (pairCoord (k := kA) (l := lA) (e4 0) *ᵥ fun p' => c3vec η ϕ ((p', Sum.inr l'), e)) r =
      zvec c η ϕ ((r, Sum.inr l'), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

theorem omegaL_B (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ) (hc : c ≠ 0)
    (r : Fin kB ⊕ Fin lB) (j : Fin 4) (κ : Fin kA) (e : ιE) :
    (pairCoord (k := kB) (l := lB) (e4 0) *ᵥ fun q' => c3vec η ϕ ((Sum.inl (j, κ), q'), e)) r =
      (if j = 0 then c⁻¹ else 0) * zvec c η ϕ ((Sum.inl κ, r), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      c3vec, zvec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases j <;> simp [e4, hc, eq_comm]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]

theorem omegaR_B (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ)
    (r : Fin kB ⊕ Fin lB) (l' : Fin lA) (e : ιE) :
    (pairCoord (k := kB) (l := lB) (e4 0) *ᵥ fun q' => c3vec η ϕ ((Sum.inr l', q'), e)) r =
      zvec c η ϕ ((Sum.inr l', r), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

end ZFaith

section ZFaith2

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

/-- The conditional vector `c η ⊕ ϕ` is faithful for Alice. -/
theorem zfaithA (H : CoordHyp At Bt η ϕ) (c : ℂ) (hc : c ≠ 0)
    (Y : Matrix (Fin kA ⊕ Fin lA) (Fin kA ⊕ Fin lA) ℂ)
    (h : (aliceOp Y : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec c η ϕ = 0) : Y = 0 := by
  set pc := pairCoord (k := kA) (l := lA) (e4 0) with hpc
  have hX : pcᴴ * Y * pc = 0 := by
    apply H.faithA
    funext ⟨⟨p, q⟩, e⟩
    rw [aliceOp_apply, Pi.zero_apply]
    show ((pcᴴ * Y * pc) *ᵥ (fun p' => c3vec η ϕ ((p', q), e))) p = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases q with ⟨j, κ⟩ | l'
    · have h1 : pc *ᵥ (fun p' => c3vec η ϕ ((p', Sum.inl (j, κ)), e)) =
          (if j = 0 then c⁻¹ else 0) • (fun r => zvec c η ϕ ((r, Sum.inl κ), e)) := by
        funext r; rw [hpc, omegaL_A η ϕ c hc]; rfl
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((r, Sum.inl κ), e)) = 0 := by
        funext r
        have := congrFun h ((r, Sum.inl κ), e)
        rw [aliceOp_apply] at this
        exact this
      rw [h1, mulVec_smul, h2, smul_zero, mulVec_zero, Pi.zero_apply]
    · have h1 : pc *ᵥ (fun p' => c3vec η ϕ ((p', Sum.inr l'), e)) =
          (fun r => zvec c η ϕ ((r, Sum.inr l'), e)) := by
        funext r; rw [hpc, omegaR_A η ϕ c]
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((r, Sum.inr l'), e)) = 0 := by
        funext r
        have := congrFun h ((r, Sum.inr l'), e)
        rw [aliceOp_apply] at this
        exact this
      rw [h1, h2, mulVec_zero, Pi.zero_apply]
  have hpp : pc * pcᴴ = 1 := pairCoord_mul_conj _ unit_e40
  calc Y = (pc * pcᴴ) * Y * (pc * pcᴴ) := by rw [hpp, Matrix.one_mul, Matrix.mul_one]
    _ = pc * (pcᴴ * Y * pc) * pcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

/-- The conditional vector `c η ⊕ ϕ` is faithful for Bob. -/
theorem zfaithB (H : CoordHyp At Bt η ϕ) (c : ℂ) (hc : c ≠ 0)
    (Y : Matrix (Fin kB ⊕ Fin lB) (Fin kB ⊕ Fin lB) ℂ)
    (h : (bobOp Y : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec c η ϕ = 0) : Y = 0 := by
  set pc := pairCoord (k := kB) (l := lB) (e4 0) with hpc
  have hX : pcᴴ * Y * pc = 0 := by
    apply H.faithB
    funext ⟨⟨p, q⟩, e⟩
    rw [bobOp_apply, Pi.zero_apply]
    show ((pcᴴ * Y * pc) *ᵥ (fun q' => c3vec η ϕ ((p, q'), e))) q = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases p with ⟨j, κ⟩ | l'
    · have h1 : pc *ᵥ (fun q' => c3vec η ϕ ((Sum.inl (j, κ), q'), e)) =
          (if j = 0 then c⁻¹ else 0) • (fun r => zvec c η ϕ ((Sum.inl κ, r), e)) := by
        funext r; rw [hpc, omegaL_B η ϕ c hc]; rfl
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((Sum.inl κ, r), e)) = 0 := by
        funext r
        have := congrFun h ((Sum.inl κ, r), e)
        rw [bobOp_apply] at this
        exact this
      rw [h1, mulVec_smul, h2, smul_zero, mulVec_zero, Pi.zero_apply]
    · have h1 : pc *ᵥ (fun q' => c3vec η ϕ ((Sum.inr l', q'), e)) =
          (fun r => zvec c η ϕ ((Sum.inr l', r), e)) := by
        funext r; rw [hpc, omegaR_B η ϕ c]
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((Sum.inr l', r), e)) = 0 := by
        funext r
        have := congrFun h ((Sum.inr l', r), e)
        rw [bobOp_apply] at this
        exact this
      rw [h1, h2, mulVec_zero, Pi.zero_apply]
  have hpp : pc * pcᴴ = 1 := pairCoord_mul_conj _ unit_e40
  calc Y = (pc * pcᴴ) * Y * (pc * pcᴴ) := by rw [hpp, Matrix.one_mul, Matrix.mul_one]
    _ = pc * (pcᴴ * Y * pc) * pcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

end ZFaith2

section Binary

variable {P Q ιE : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype ιE] [DecidableEq ιE]

/-- Equal (or, after complementing, opposite) binary outcomes on `z`. -/
theorem binary (z : (P × Q) × ιE → ℂ) (E1 E2 : Matrix P P ℂ) (F1 F2 : Matrix Q Q ℂ)
    (hE : E1 + E2 = 1) (hF : F1 + F2 = 1)
    (h12 : (jointOp E1 F2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0)
    (h21 : (jointOp E2 F1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0) :
    (aliceOp (E1 - E2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp (F1 - F2) *ᵥ z ∧
    (aliceOp (E1 * E2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0 ∧
    (bobOp (F1 * F2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0 := by
  have a1 : (aliceOp E1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp F1 *ᵥ z := by
    have e1 : (aliceOp E1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F1 *ᵥ z + jointOp E1 F2 *ᵥ z := by
      rw [← aliceOp_bobOp, ← aliceOp_bobOp, ← add_mulVec, ← Matrix.mul_add, ← bobOp_add, hF,
        bobOp_one, Matrix.mul_one]
    have e2 : (bobOp F1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F1 *ᵥ z + jointOp E2 F1 *ᵥ z := by
      rw [← bobOp_aliceOp, ← bobOp_aliceOp, ← add_mulVec, ← Matrix.mul_add, ← aliceOp_add, hE,
        aliceOp_one, Matrix.mul_one]
    rw [e1, e2, h12, h21]
  have a2 : (aliceOp E2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp F2 *ᵥ z := by
    have e1 : (aliceOp E2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E2 F1 *ᵥ z + jointOp E2 F2 *ᵥ z := by
      rw [← aliceOp_bobOp, ← aliceOp_bobOp, ← add_mulVec, ← Matrix.mul_add, ← bobOp_add, hF,
        bobOp_one, Matrix.mul_one]
    have e2 : (bobOp F2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F2 *ᵥ z + jointOp E2 F2 *ᵥ z := by
      rw [← bobOp_aliceOp, ← bobOp_aliceOp, ← add_mulVec, ← Matrix.mul_add, ← aliceOp_add, hE,
        aliceOp_one, Matrix.mul_one]
    rw [e1, e2, h12, h21]
  refine ⟨?_, ?_, ?_⟩
  · rw [aliceOp_sub, bobOp_sub, sub_mulVec, sub_mulVec, a1, a2]
  · rw [aliceOp_mul, ← mulVec_mulVec, a2, mulVec_mulVec, aliceOp_bobOp, h12]
  · rw [bobOp_mul, ← mulVec_mulVec, ← a2, mulVec_mulVec, bobOp_aliceOp, h21]

end Binary

theorem restrict_zero {A A' B B' ιE : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype ιE] [DecidableEq ιE]
    (pa : Matrix A' A ℂ) (pb : Matrix B' B ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X * (paᴴ * pa) = X) (hY : Y * (pbᴴ * pb) = Y) (v : (A × B) × ιE → ℂ) :
    (jointOp (pa * X * paᴴ) (pb * Y * pbᴴ) : Matrix ((A' × B') × ιE) _ ℂ) *ᵥ
        (((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) =
      ((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ((jointOp X Y : Matrix ((A × B) × ιE) _ ℂ) *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · congr 1
    · rw [Matrix.mul_assoc, Matrix.mul_assoc pa X, hX]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc pb Y, hY]

theorem c21 : ∑ i, ((e4 0 i * hv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((1 : ℝ) * (-1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((0 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring
theorem c31 : ∑ i, ((e4 2 i * hv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((0 : ℝ) * (-1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((1 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring
theorem c22 : ∑ i, ((e4 0 i * kv i : ℝ) : ℂ) = 1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((1 : ℝ) * (1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((0 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = 1 / 2
  push_cast; ring
theorem c32 : ∑ i, ((e4 2 i * kv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((0 : ℝ) * (1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((1 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring

/-! ### Algebraic helpers for the binary differences -/

theorem refl_of_proj {n : Type} [Fintype n] [DecidableEq n] (E1 E2 : Matrix n n ℂ)
    (h1 : E1 + E2 = 1) (h2 : E1 * E2 = 0) : (E1 - E2) * (E1 - E2) = 1 := by
  have hE2 : E2 = 1 - E1 := by rw [← h1]; abel
  subst hE2
  have hsq : E1 * E1 = E1 := by
    have := h2; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this.symm
  simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, hsq]
  abel

/-- `J = (−I_K) ⊕ I_L`. -/
def Jm (k l : ℕ) : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ := Matrix.fromBlocks (-1) 0 0 1

theorem block_form {k l : ℕ} (R : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ)
    (hJ : R * Jm k l + Jm k l * R = 0) (hH : Rᴴ = R) (hR : R * R = 1) :
    ∃ U : Matrix (Fin k) (Fin l) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ R = swapBlock U := by
  rw [← fromBlocks_toBlocks R] at hJ hH hR ⊢
  set A := R.toBlocks₁₁
  set B := R.toBlocks₁₂
  set C := R.toBlocks₂₁
  set D := R.toBlocks₂₂
  unfold Jm at hJ
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero,
    fromBlocks_inj] at hJ
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    Matrix.one_mul, Matrix.zero_mul] at hJ
  obtain ⟨hA, -, -, hD⟩ := hJ
  have hA0 : A = 0 := by
    have : (2 : ℂ) • A = 0 := by rw [two_smul, ← neg_neg (A + A), neg_add, hA, neg_zero]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hD0 : D = 0 := by
    have : (2 : ℂ) • D = 0 := by rw [two_smul]; exact hD
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  rw [fromBlocks_conjTranspose, fromBlocks_inj] at hH
  have hC : C = Bᴴ := hH.2.2.1.symm
  rw [hA0, hD0, hC] at hR
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hR
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hR
  refine ⟨B, hR.1, hR.2.2.2, ?_⟩
  rw [hA0, hD0, hC]
  rfl

section JAct

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem JA_zvec (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    (aliceOp (Jm kA lA) : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = zvec (-1 / 2) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [aliceOp_apply]
  rcases p with a | l <;> rcases q with b | l' <;>
    simp [Jm, Fintype.sum_sum_type, zvec, one_apply] <;> ring

theorem JB_zvec (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    (bobOp (Jm kB lB) : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = zvec (-1 / 2) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [bobOp_apply]
  rcases p with a | l <;> rcases q with b | l' <;>
    simp [Jm, Fintype.sum_sum_type, zvec, one_apply] <;> ring

end JAct

/-- A Hermitian operator supported in a Hermitian `Π = p†p` with `pp† = 1` is `p†(pXp†)p`. -/
theorem unproject {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (X : Matrix n n ℂ) (hX : Xᴴ = X) (hs : X * (pᴴ * p) = X) :
    pᴴ * (p * X * pᴴ) * p = X := by
  have hs' : (pᴴ * p) * X = X := by
    have := congrArg conjTranspose hs
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX] at this
  calc pᴴ * (p * X * pᴴ) * p = (pᴴ * p) * X * (pᴴ * p) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hs', hs]

/-! ### The coordinate form of Lemma C.2 -/

section Main

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem restr_sum {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (hp : p * pᴴ = 1) (X Y : Matrix n n ℂ) (hXY : X + Y = pᴴ * p) :
    p * X * pᴴ + p * Y * pᴴ = 1 := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, hXY, ← Matrix.mul_assoc, hp, Matrix.one_mul, hp]

theorem restr_herm {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (X : Matrix n n ℂ) (hX : Xᴴ = X) : (p * X * pᴴ)ᴴ = p * X * pᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]

theorem coord_main (H : CoordHyp At Bt η ϕ) :
    ∃ (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ),
      UA * UAᴴ = 1 ∧ UAᴴ * UA = 1 ∧ UB * UBᴴ = 1 ∧ UBᴴ * UB = 1 ∧
      ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η ∧
      At 2 3 - At 2 2 = (pairCoord (k := kA) (l := lA) (e4 0))ᴴ * swapBlock UA *
        pairCoord (k := kA) (l := lA) (e4 0) ∧
      At 3 3 - At 3 2 = (pairCoord (k := kA) (l := lA) (e4 2))ᴴ * swapBlock UA *
        pairCoord (k := kA) (l := lA) (e4 2) ∧
      Bt 1 3 - Bt 1 2 = (pairCoord (k := kB) (l := lB) hv)ᴴ * swapBlock UB *
        pairCoord (k := kB) (l := lB) hv ∧
      Bt 2 3 - Bt 2 2 = (pairCoord (k := kB) (l := lB) kv)ᴴ * swapBlock UB *
        pairCoord (k := kB) (l := lB) kv := by
  set pA2 := pairCoord (k := kA) (l := lA) (e4 0) with hpA2
  set pA3 := pairCoord (k := kA) (l := lA) (e4 2) with hpA3
  set pB1 := pairCoord (k := kB) (l := lB) hv with hpB1
  set pB2 := pairCoord (k := kB) (l := lB) kv with hpB2
  have uA2 : pA2 * pA2ᴴ = 1 := pairCoord_mul_conj _ unit_e40
  have uA3 : pA3 * pA3ᴴ = 1 := pairCoord_mul_conj _ unit_e42
  have uB1 : pB1 * pB1ᴴ = 1 := pairCoord_mul_conj _ unit_hv
  have uB2 : pB2 * pB2ᴴ = 1 := pairCoord_mul_conj _ unit_kv
  have PA2 : pA2ᴴ * pA2 = coordProj 0 + coordProj 4 := PiA2
  have PA3 : pA3ᴴ * pA3 = coordProj 2 + coordProj 4 := PiA3
  have PB1 : pB1ᴴ * pB1 = blockOf HH := PiB1
  have PB2 : pB2ᴴ * pB2 = blockOf KK := PiB2
  obtain ⟨s22, s23, sum2⟩ := pairA2 H
  obtain ⟨s32, s33, sum3⟩ := pairA3 H
  obtain ⟨t12, t13, sumB1⟩ := pairB1 H
  obtain ⟨t22, t23, sumB2⟩ := pairB2 H
  rw [← PA2] at s22 s23 sum2
  rw [← PA3] at s32 s33 sum3
  rw [← PB1] at t12 t13 sumB1
  rw [← PB2] at t22 t23 sumB2
  -- restricted effects
  set E22 := pA2 * At 2 2 * pA2ᴴ
  set E23 := pA2 * At 2 3 * pA2ᴴ
  set E32 := pA3 * At 3 2 * pA3ᴴ
  set E33 := pA3 * At 3 3 * pA3ᴴ
  set F12 := pB1 * Bt 1 2 * pB1ᴴ
  set F13 := pB1 * Bt 1 3 * pB1ᴴ
  set F22 := pB2 * Bt 2 2 * pB2ᴴ
  set F23 := pB2 * Bt 2 3 * pB2ᴴ
  have hE2 : E23 + E22 = 1 := restr_sum pA2 uA2 _ _ (by rw [add_comm]; exact sum2)
  have hE3 : E33 + E32 = 1 := restr_sum pA3 uA3 _ _ (by rw [add_comm]; exact sum3)
  have hF1 : F13 + F12 = 1 := restr_sum pB1 uB1 _ _ (by rw [add_comm]; exact sumB1)
  have hF2 : F23 + F22 = 1 := restr_sum pB2 uB2 _ _ (by rw [add_comm]; exact sumB2)
  have hF2' : F22 + F23 = 1 := restr_sum pB2 uB2 _ _ sumB2
  -- conditional vectors
  have z21 : ((pA2 ⊗ₖ pB1) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c21]
  have z31 : ((pA3 ⊗ₖ pB1) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c31]
  have z22 : ((pA2 ⊗ₖ pB2) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (1 / 2) η ϕ := by
    rw [pcz, c22]
  have z32 : ((pA3 ⊗ₖ pB2) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c32]
  -- zero conditions on the conditional vectors
  have Z : ∀ (x : Fin 4) (y : Fin 3) (a b : Fin 5) {A' B' : Type} [Fintype A'] [DecidableEq A']
      [Fintype B'] [DecidableEq B'] (pa : Matrix A' (XS kA lA) ℂ) (pb : Matrix B' (XS kB lB) ℂ),
      At x a * (paᴴ * pa) = At x a → Bt y b * (pbᴴ * pb) = Bt y b → rawZ x y a b = 0 →
      (jointOp (pa * At x a * paᴴ) (pb * Bt y b * pbᴴ) : Matrix ((A' × B') × ιE) _ ℂ) *ᵥ
        (((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ) = 0 := by
    intro x y a b A' B' _ _ _ _ pa pb ha hb hr
    rw [restrict_zero pa pb _ _ ha hb, H.zero x y a b (lose hr), mulVec_zero]
  have b21 := binary (zvec (-1 / 2) η ϕ) E23 E22 F13 F12 hE2 hF1
    (by rw [← z21]; exact Z 2 1 3 2 pA2 pB1 s23 t12 (by decide))
    (by rw [← z21]; exact Z 2 1 2 3 pA2 pB1 s22 t13 (by decide))
  have b31 := binary (zvec (-1 / 2) η ϕ) E33 E32 F13 F12 hE3 hF1
    (by rw [← z31]; exact Z 3 1 3 2 pA3 pB1 s33 t12 (by decide))
    (by rw [← z31]; exact Z 3 1 2 3 pA3 pB1 s32 t13 (by decide))
  have b22 := binary (zvec (1 / 2) η ϕ) E23 E22 F22 F23 hE2 hF2'
    (by rw [← z22]; exact Z 2 2 3 3 pA2 pB2 s23 t23 (by decide))
    (by rw [← z22]; exact Z 2 2 2 2 pA2 pB2 s22 t22 (by decide))
  have b32 := binary (zvec (-1 / 2) η ϕ) E33 E32 F23 F22 hE3 hF2
    (by rw [← z32]; exact Z 3 2 3 2 pA3 pB2 s33 t22 (by decide))
    (by rw [← z32]; exact Z 3 2 2 3 pA3 pB2 s32 t23 (by decide))
  have hm : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hp : (1 / 2 : ℂ) ≠ 0 := by norm_num
  set R := E23 - E22 with hR
  set R' := E33 - E32 with hR'
  set C := F13 - F12 with hC
  set D := F23 - F22 with hD
  have hRR' : R = R' := by
    have := zfaithA H (-1 / 2) hm (R - R') (by rw [aliceOp_sub, sub_mulVec, b21.1, b31.1, sub_self])
    exact sub_eq_zero.mp this
  have hCD : C = D := by
    have := zfaithB H (-1 / 2) hm (C - D) (by rw [bobOp_sub, sub_mulVec, ← b31.1, b32.1, sub_self])
    exact sub_eq_zero.mp this
  -- reflections
  have hRsq : R * R = 1 := refl_of_proj _ _ hE2 (zfaithA H (-1 / 2) hm _ b21.2.1)
  have hCsq : C * C = 1 := refl_of_proj _ _ hF1 (zfaithB H (-1 / 2) hm _ b21.2.2)
  have hRH : Rᴴ = R := by
    rw [hR, conjTranspose_sub, restr_herm _ _ (H.herA 2 3), restr_herm _ _ (H.herA 2 2)]
  have hCH : Cᴴ = C := by
    rw [hC, conjTranspose_sub, restr_herm _ _ (H.herB 1 3), restr_herm _ _ (H.herB 1 2)]
  -- anticommutation with J
  have hb22 : (aliceOp R : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = -((bobOp C : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ) := by
    rw [b22.1, bobOp_sub, sub_mulVec, ← neg_sub, ← sub_mulVec, ← bobOp_sub, ← hD, ← hCD]
  have hJA : R * Jm kA lA + Jm kA lA * R = 0 := by
    apply zfaithA H (1 / 2) hp
    rw [aliceOp_add, add_mulVec, aliceOp_mul, aliceOp_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      JA_zvec, b21.1, hb22, ← JA_zvec η ϕ, mulVec_mulVec, bobOp_aliceOp, ← aliceOp_bobOp,
      ← mulVec_mulVec, mulVec_neg, add_neg_cancel]
  have hJB : C * Jm kB lB + Jm kB lB * C = 0 := by
    apply zfaithB H (1 / 2) hp
    rw [bobOp_add, add_mulVec, bobOp_mul, bobOp_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      JB_zvec, ← b21.1, ← JB_zvec η ϕ, mulVec_mulVec, aliceOp_bobOp, ← bobOp_aliceOp,
      ← mulVec_mulVec, hb22, mulVec_neg, neg_add_cancel]
  obtain ⟨UA, hUA1, hUA2, hRU⟩ := block_form R hJA hRH hRsq
  obtain ⟨UB, hUB1, hUB2, hCU⟩ := block_form C hJB hCH hCsq
  -- the amplitude relation (4.7)
  have h47 : ∀ (κ : Fin kA) (l' : Fin lB) (e : ιE),
      ∑ l, UA κ l * ϕ ((l, l'), e) = ∑ κ', star (UB κ' l') * ((-1 / 2) * η ((κ, κ'), e)) := by
    intro κ l' e
    have := congrFun b21.1 ((Sum.inl κ, Sum.inr l'), e)
    rw [aliceOp_apply, bobOp_apply, hRU, hCU] at this
    simpa [swapBlock, Fintype.sum_sum_type, zvec, conjTranspose_apply] using this
  have hUB1' : ∀ a b : Fin kB, ∑ l', UB a l' * star (UB b l') = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hUB1 a) b
    simpa [mul_apply, conjTranspose_apply, one_apply] using this
  refine ⟨UA, UB, hUA1, hUA2, hUB1, hUB2, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨⟨κ, κ''⟩, e⟩
    rw [kron3_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ l, ∑ l', UA κ l * (-UB) κ'' l' * ϕ ((l, l'), e)
        = ∑ l', (-UB κ'' l') * ∑ l, UA κ l * ϕ ((l, l'), e) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _
          simp only [Matrix.neg_apply]; ring
      _ = ∑ l', (-UB κ'' l') * ∑ κ', star (UB κ' l') * ((-1 / 2) * η ((κ, κ'), e)) := by
          simp_rw [h47]
      _ = (1 / 2) * ∑ κ', (∑ l', UB κ'' l' * star (UB κ' l')) * η ((κ, κ'), e) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro κ' _
          try rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l' _
          ring
      _ = (1 / 2) * η ((κ, κ''), e) := by
          simp_rw [hUB1', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have hsupp : (At 2 3 - At 2 2) * (pA2ᴴ * pA2) = At 2 3 - At 2 2 := by
      rw [Matrix.sub_mul, s23, s22]
    have hherm : (At 2 3 - At 2 2)ᴴ = At 2 3 - At 2 2 := by
      rw [conjTranspose_sub, H.herA, H.herA]
    rw [← hRU, hR, show E23 - E22 = pA2 * (At 2 3 - At 2 2) * pA2ᴴ by
      simp only [E23, E22, Matrix.mul_sub, Matrix.sub_mul], unproject pA2 _ hherm hsupp]
  · have hsupp : (At 3 3 - At 3 2) * (pA3ᴴ * pA3) = At 3 3 - At 3 2 := by
      rw [Matrix.sub_mul, s33, s32]
    have hherm : (At 3 3 - At 3 2)ᴴ = At 3 3 - At 3 2 := by
      rw [conjTranspose_sub, H.herA, H.herA]
    rw [← hRU, hRR', hR', show E33 - E32 = pA3 * (At 3 3 - At 3 2) * pA3ᴴ by
      simp only [E33, E32, Matrix.mul_sub, Matrix.sub_mul], unproject pA3 _ hherm hsupp]
  · have hsupp : (Bt 1 3 - Bt 1 2) * (pB1ᴴ * pB1) = Bt 1 3 - Bt 1 2 := by
      rw [Matrix.sub_mul, t13, t12]
    have hherm : (Bt 1 3 - Bt 1 2)ᴴ = Bt 1 3 - Bt 1 2 := by
      rw [conjTranspose_sub, H.herB, H.herB]
    rw [← hCU, hC, show F13 - F12 = pB1 * (Bt 1 3 - Bt 1 2) * pB1ᴴ by
      simp only [F13, F12, Matrix.mul_sub, Matrix.sub_mul], unproject pB1 _ hherm hsupp]
  · have hsupp : (Bt 2 3 - Bt 2 2) * (pB2ᴴ * pB2) = Bt 2 3 - Bt 2 2 := by
      rw [Matrix.sub_mul, t23, t22]
    have hherm : (Bt 2 3 - Bt 2 2)ᴴ = Bt 2 3 - Bt 2 2 := by
      rw [conjTranspose_sub, H.herB, H.herB]
    rw [← hCU, hCD, hD, show F23 - F22 = pB2 * (Bt 2 3 - Bt 2 2) * pB2ᴴ by
      simp only [F23, F22, Matrix.mul_sub, Matrix.sub_mul], unproject pB2 _ hherm hsupp]

end Main

/-! ### Part I: from the strategy to the coordinate hypotheses -/

section PartI

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem sum4_perm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_comm)]

theorem sum3_perm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]

/-- Diagonal of `Z ρ_A Z†` as a sum of squares of `(Z ⊗ I ⊗ I) Ω`. -/
theorem diag_A (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ) (a : ιA) :
    (Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) * Zᴴ) a a =
      ∑ b, ∑ e, ((aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e) *
        star (((aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e)) := by
  simp only [aliceOp_apply, reducedA, WildeQIT.partialTraceRight, mul_apply, of_apply,
    vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul]
  rw [sum4_perm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a'' _
  apply Finset.sum_congr rfl; intro a' _
  ring

theorem diag_B (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ) (b : ιB) :
    (Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) * Zᴴ) b b =
      ∑ a, ∑ e, ((bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e) *
        star (((bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e)) := by
  simp only [bobOp_apply, reducedB, WildeQIT.partialTraceLeft, WildeQIT.partialTraceRight,
    mul_apply, of_apply, vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [sum4_perm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b'' _
  apply Finset.sum_congr rfl; intro b' _
  ring

theorem sum_sq_zero {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℂ)
    (h : ∑ x, ∑ y, f x y * star (f x y) = 0) : ∀ x y, f x y = 0 := by
  have hre : ∑ x, ∑ y, ‖f x y‖ ^ 2 = 0 := by
    have : ((∑ x, ∑ y, ‖f x y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h]; push_cast
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [Complex.star_def, Complex.mul_conj']
    exact_mod_cast this
  intro x y
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    Finset.sum_nonneg (fun y _ => by positivity))).mp hre x (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).mp h1 y (Finset.mem_univ _)
  simpa using h2

theorem aliceOp_zero_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ)
    (hZ : Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0) :
    (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  funext ⟨⟨a, b⟩, e⟩
  have h := diag_A Ω Z a
  rw [hZ, Matrix.zero_mul, Matrix.zero_apply] at h
  exact sum_sq_zero _ h.symm b e

theorem bobOp_zero_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ)
    (hZ : Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0) :
    (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  funext ⟨⟨a, b⟩, e⟩
  have h := diag_B Ω Z b
  rw [hZ, Matrix.zero_mul, Matrix.zero_apply] at h
  exact sum_sq_zero _ h.symm a e

theorem mul_reducedA_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ)
    (h : (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) :
    Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0 := by
  ext a a''
  simp only [reducedA, WildeQIT.partialTraceRight, mul_apply, of_apply, vecMulVec_apply,
    Pi.star_apply, Matrix.zero_apply, Finset.mul_sum]
  rw [sum3_perm]
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro e _
  have := congrFun h ((a, b), e)
  rw [aliceOp_apply] at this
  calc ∑ a', Z a a' * (Ω ((a', b), e) * star (Ω ((a'', b), e)))
      = (∑ a', Z a a' * Ω ((a', b), e)) * star (Ω ((a'', b), e)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _; ring
    _ = 0 := by rw [this]; simp

theorem mul_reducedB_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ)
    (h : (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) :
    Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0 := by
  ext b b''
  simp only [reducedB, WildeQIT.partialTraceLeft, WildeQIT.partialTraceRight, mul_apply, of_apply,
    vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, Finset.mul_sum]
  rw [sum3_perm]
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro e _
  have := congrFun h ((a, b), e)
  rw [bobOp_apply] at this
  calc ∑ b', Z b b' * (Ω ((a, b'), e) * star (Ω ((a, b''), e)))
      = (∑ b', Z b b' * Ω ((a, b'), e)) * star (Ω ((a, b''), e)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b' _; ring
    _ = 0 := by rw [this]; simp

end PartI

/-! ### Supports, faithfulness and perfect play -/

theorem trace_partial {P ιE : Type} [Fintype P] [DecidableEq P] [Fintype ιE] [DecidableEq ιE]
    (Ω : P × ιE → ℂ) (X : Matrix P P ℂ) :
    Matrix.trace (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) * X) =
      star Ω ⬝ᵥ ((X ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) := by
  unfold WildeQIT.partialTraceRight
  simp only [Matrix.trace, Matrix.diag, mul_apply, of_apply, vecMulVec_apply, dotProduct,
    mulVec, kroneckerMap_apply, one_apply, Pi.star_apply, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro p' _
  ring


theorem mat_ext_mulVec {m n : Type} [Fintype n] [DecidableEq n] (M N : Matrix m n ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem supp_mul {n : Type} [Fintype n] [DecidableEq n] (s ρ : Matrix n n ℂ) (hs : IsSupportProj s ρ) :
    s * ρ = ρ := by
  apply mat_ext_mulVec
  intro v
  have hv : ρ *ᵥ v ∈ LinearMap.range s.mulVecLin := by
    rw [hs.2.2]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_apply] at hu
  rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hs.2.1]

theorem mul_supp_zero {n : Type} [Fintype n] [DecidableEq n] (s ρ Z : Matrix n n ℂ)
    (hs : IsSupportProj s ρ) (hZ : Z * ρ = 0) : Z * s = 0 := by
  apply mat_ext_mulVec
  intro v
  have hv : s *ᵥ v ∈ LinearMap.range ρ.mulVecLin := by
    rw [← hs.2.2]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_apply] at hu
  rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hZ, zero_mulVec, zero_mulVec]

section Supp

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem aliceOp_supp (Ω : (ιA × ιB) × ιE → ℂ) (sA : Matrix ιA ιA ℂ)
    (hs : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))) :
    (aliceOp sA : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
  have h := aliceOp_zero_of Ω (1 - sA) (by rw [Matrix.sub_mul, Matrix.one_mul, supp_mul _ _ hs, sub_self])
  rw [aliceOp_sub, aliceOp_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

theorem bobOp_supp (Ω : (ιA × ιB) × ιE → ℂ) (sB : Matrix ιB ιB ℂ)
    (hs : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))) :
    (bobOp sB : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
  have h := bobOp_zero_of Ω (1 - sB) (by rw [Matrix.sub_mul, Matrix.one_mul, supp_mul _ _ hs, sub_self])
  rw [bobOp_sub, bobOp_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

theorem faithful_A (Ω : (ιA × ιB) × ιE → ℂ) (sA : Matrix ιA ιA ℂ)
    (hs : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (Z : Matrix ιA ιA ℂ) (h : (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sA = 0 :=
  mul_supp_zero _ _ _ hs (mul_reducedA_of Ω Z h)

theorem faithful_B (Ω : (ιA × ιB) × ιE → ℂ) (sB : Matrix ιB ιB ℂ)
    (hs : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (Z : Matrix ιB ιB ℂ) (h : (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sB = 0 :=
  mul_supp_zero _ _ _ hs (mul_reducedB_of Ω Z h)

end Supp

theorem pred_iff_win' (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    G5.predicate x y a b = true ↔ win x y a b := by
  simp [G5]

theorem lost_zero (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    S.outcomeProbability x y a b = 0 := by
  have hnn : ∀ x y a b, 0 ≤ S.outcomeProbability x y a b := S.outcomeProbability_nonneg
  set L : Fin 4 → Fin 3 → ℝ := fun x y => ∑ a, ∑ b,
    if G5.predicate x y a b = true then 0 else S.outcomeProbability x y a b
  have hL : ∀ x y, 0 ≤ L x y := fun x y =>
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by split_ifs; exacts [le_rfl, hnn _ _ _ _]))
  have hsplit : ∀ x y, L x y = 1 - ∑ a, ∑ b,
      if G5.predicate x y a b = true then S.outcomeProbability x y a b else 0 := by
    intro x y
    rw [← S.outcomeProbability_normalized x y, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> ring
  have htot : ∑ x, ∑ y, G5.questionWeight x y * L x y = 0 := by
    have h1 : ∑ x, ∑ y, G5.questionWeight x y * L x y =
        (∑ x, ∑ y, G5.questionWeight x y) - S.winProbability := by
      unfold SelfTestG5.QPR.Strategy.winProbability
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      rw [hsplit]; ring
    rw [h1, G5.weight_normalized, hS, sub_self]
  have hw : ∀ x y, G5.questionWeight x y = 1 / 12 := fun _ _ => rfl
  have hxy : L x y = 0 := by
    have hterm : ∀ x y, 0 ≤ G5.questionWeight x y * L x y := fun x y =>
      mul_nonneg (G5.weight_nonneg x y) (hL x y)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg (fun y _ => hterm x y))).mp htot x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm x y)).mp h1 y (Finset.mem_univ _)
    rw [hw] at h2
    linarith [hL x y]
  have hnp : ¬ (G5.predicate x y a b = true) := fun h => hl ((pred_iff_win' x y a b).mp h)
  have hab : ∀ a b, 0 ≤ (if G5.predicate x y a b = true then 0 else S.outcomeProbability x y a b) :=
    fun a b => by split_ifs; exacts [le_rfl, hnn _ _ _ _]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => hab a b))).mp hxy a (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hab a b)).mp h1 b (Finset.mem_univ _)
  simpa [hnp] using h2

open scoped ComplexOrder in
theorem perfect_zero (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω)
    (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) :
      Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  have hP := lost_zero S hS x y a b hl
  unfold SelfTestG5.QPR.Strategy.outcomeProbability SelfTestG5.QPR.Strategy.jointEffect at hP
  rw [← hΩ, trace_partial] at hP
  have hpsd : (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) :
      Matrix ((S.Alice × S.Bob) × ιE) _ ℂ).PosSemidef :=
    (((S.aliceMeasurement x).positive a).kronecker ((S.bobMeasurement y).positive b)).kronecker
      PosSemidef.one
  have hnn := hpsd.dotProduct_mulVec_nonneg Ω
  apply (hpsd.dotProduct_mulVec_zero_iff Ω).mp
  apply Complex.ext
  · exact hP
  · exact ((Complex.nonneg_iff.mp hnn).2).symm

theorem jointOp_mul {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] (X1 X2 : Matrix ιA ιA ℂ) (Y1 Y2 : Matrix ιB ιB ℂ) :
    (jointOp (X1 * X2) (Y1 * Y2) : Matrix ((ιA × ιB) × ιE) _ ℂ) = jointOp X1 Y1 * jointOp X2 Y2 := by
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem conj_kron {ιA ιB ιE κA κB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (CA : Matrix κA ιA ℂ) (CB : Matrix κB ιB ℂ) (X : Matrix κA κA ℂ) (sB : Matrix ιB ιB ℂ)
    (hB : CBᴴ * CB = sB) :
    ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * (aliceOp X : Matrix ((κA × κB) × ιE) _ ℂ) *
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) = aliceOp (CAᴴ * X * CA) * bobOp sB := by
  unfold aliceOp bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hB]

theorem conj_kronB {ιA ιB ιE κA κB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (CA : Matrix κA ιA ℂ) (CB : Matrix κB ιB ℂ) (Y : Matrix κB κB ℂ) (sA : Matrix ιA ιA ℂ)
    (hA : CAᴴ * CA = sA) :
    ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * (bobOp Y : Matrix ((κA × κB) × ιE) _ ℂ) *
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) = bobOp (CBᴴ * Y * CB) * aliceOp sA := by
  unfold aliceOp bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hA]

end W59C2


namespace W59G

open SelfTestG5 W59C2

theorem mat_ext_mulVec' {m n : Type} [Fintype n] [DecidableEq n] (M N : Matrix m n ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem exists_supportProj {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) : ∃ s : Matrix n n ℂ, IsSupportProj s ρ := by
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set d : n → ℂ := RCLike.ofReal ∘ hρ.eigenvalues with hd
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : ρ = U * diagonal d * star U := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set ind : n → ℂ := fun i => if d i = 0 then 0 else 1 with hind
  set dinv : n → ℂ := fun i => (d i)⁻¹ with hdinv
  have hdreal : ∀ i, star (d i) = d i := by
    intro i; simp [hd, Function.comp]
  have h1 : diagonal ind * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [hind]; split_ifs with h <;> simp [h]
  have h2 : diagonal d * diagonal dinv = diagonal ind := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [hind, hdinv]
    split_ifs with h
    · simp [h]
    · exact mul_inv_cancel₀ h
  have h3 : diagonal ind * diagonal ind = diagonal ind := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [hind]; split_ifs <;> simp
  have hindH : (diagonal ind)ᴴ = diagonal ind := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp only [hind, Pi.star_apply]
    split_ifs <;> simp
  refine ⟨U * diagonal ind * star U, ?_, ?_, ?_⟩
  · show (U * diagonal ind * star U)ᴴ = U * diagonal ind * star U
    rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      hindH, Matrix.mul_assoc]
  · calc U * diagonal ind * star U * (U * diagonal ind * star U)
        = U * diagonal ind * (star U * U) * diagonal ind * star U := by simp only [Matrix.mul_assoc]
      _ = U * diagonal ind * star U := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U, h3]
  · apply le_antisymm
    · rintro x ⟨v, rfl⟩
      refine ⟨(U * diagonal dinv * star U) *ᵥ v, ?_⟩
      simp only [mulVecLin_apply]
      rw [mulVec_mulVec, hspec]
      congr 1
      calc U * diagonal d * star U * (U * diagonal dinv * star U)
          = U * (diagonal d * (star U * U) * diagonal dinv) * star U := by simp only [Matrix.mul_assoc]
        _ = U * diagonal ind * star U := by rw [hU1, Matrix.mul_one, h2]
    · rintro x ⟨v, rfl⟩
      refine ⟨ρ *ᵥ v, ?_⟩
      simp only [mulVecLin_apply]
      rw [mulVec_mulVec]
      congr 1
      rw [hspec]
      calc U * diagonal ind * star U * (U * diagonal d * star U)
          = U * (diagonal ind * (star U * U) * diagonal d) * star U := by simp only [Matrix.mul_assoc]
        _ = U * diagonal d * star U := by rw [hU1, Matrix.mul_one, h1]

/-! ### Two purifications see the same linear constraints -/

theorem sum3_perm' {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]

theorem quad_eq {P E : Type} [Fintype P] [Fintype E] (Ω : P × E → ℂ) (f : P → ℂ) :
    ∑ e, (∑ p, f p * Ω (p, e)) * star (∑ p, f p * Ω (p, e)) =
      ∑ p, ∑ p', f p * star (f p') * WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) p p' := by
  calc ∑ e, (∑ p, f p * Ω (p, e)) * star (∑ p, f p * Ω (p, e))
      = ∑ e, ∑ p, ∑ p', f p * star (f p') * (Ω (p, e) * star (Ω (p', e))) := by
        apply Finset.sum_congr rfl; intro e _
        rw [star_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro p' _
        rw [star_mul']; ring
    _ = ∑ p, ∑ p', ∑ e, f p * star (f p') * (Ω (p, e) * star (Ω (p', e))) := sum3_perm' _
    _ = _ := by
        simp only [WildeQIT.partialTraceRight, of_apply, vecMulVec_apply, Pi.star_apply,
          Finset.mul_sum]

theorem transfer {P E1 E2 : Type} [Fintype P] [Fintype E1] [Fintype E2]
    (Ω1 : P × E1 → ℂ) (Ω2 : P × E2 → ℂ)
    (h : WildeQIT.partialTraceRight (vecMulVec Ω1 (star Ω1)) =
      WildeQIT.partialTraceRight (vecMulVec Ω2 (star Ω2)))
    (f : P → ℂ) (h1 : ∀ e, ∑ p, f p * Ω1 (p, e) = 0) : ∀ e, ∑ p, f p * Ω2 (p, e) = 0 := by
  have h0 : ∑ e, (∑ p, f p * Ω2 (p, e)) * star (∑ p, f p * Ω2 (p, e)) = 0 := by
    rw [quad_eq, ← h, ← quad_eq]
    simp [h1]
  intro e
  have hre : ∑ e, ‖∑ p, f p * Ω2 (p, e)‖ ^ 2 = 0 := by
    have : ((∑ e, ‖∑ p, f p * Ω2 (p, e)‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h0]; push_cast
      apply Finset.sum_congr rfl; intro e _
      rw [Complex.star_def, Complex.mul_conj']
    exact_mod_cast this
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by positivity)).mp hre e (Finset.mem_univ _)
  simpa using this

theorem ptr_local {P Q E : Type} [Fintype P] [Fintype Q] [Fintype E] [DecidableEq E]
    (C : Matrix Q P ℂ) (Ω : P × E → ℂ) :
    WildeQIT.partialTraceRight (vecMulVec ((C ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ Ω)
      (star ((C ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ Ω))) =
      C * WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) * Cᴴ := by
  ext q q'
  simp only [WildeQIT.partialTraceRight, of_apply, vecMulVec_apply, Pi.star_apply, mul_apply,
    conjTranspose_apply, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_eq']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p' _
  apply Finset.sum_congr rfl; intro e _
  ring

/-! ### Support preservation (C.14) -/

open scoped ComplexOrder in
theorem psd_neg_zero {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (h1 : A.PosSemidef)
    (h2 : (-A).PosSemidef) : A = 0 := by
  apply mat_ext_mulVec'
  intro v
  rw [zero_mulVec]
  apply (h1.dotProduct_mulVec_zero_iff v).mp
  have a := h1.dotProduct_mulVec_nonneg v
  have b := h2.dotProduct_mulVec_nonneg v
  rw [neg_mulVec, dotProduct_neg] at b
  exact le_antisymm (neg_nonneg.mp b) a

open scoped ComplexOrder in
/-- `E − E² ≥ 0` for `0 ≤ E ≤ I`. -/
theorem sub_sq_psd {n : Type} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ) (hE : E.PosSemidef)
    (hE1 : (1 - E).PosSemidef) : (E - E * E).PosSemidef := by
  have hH : Eᴴ = E := hE.1
  have hH1 : (1 - E)ᴴ = 1 - E := hE1.1
  have h := (hE.conjTranspose_mul_mul_same (1 - E)).add (hE1.conjTranspose_mul_mul_same E)
  rw [hH1, hH] at h
  have e : (1 - E) * E * (1 - E) + E * (1 - E) * E = E - E * E := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  rwa [e] at h

open scoped ComplexOrder in
/-- (C.14): if `sEs` is a projection on the support then `E` preserves the support. -/
theorem supp_preserve {n : Type} [Fintype n] [DecidableEq n] (E s : Matrix n n ℂ)
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) (hs : sᴴ = s) (hss : s * s = s)
    (hP : (s * E * s) * (s * E * s) = s * E * s) : (1 - s) * E * s = 0 := by
  have hEH : Eᴴ = E := hE.1
  set Y := (1 - s) * E * s with hY
  have hYY : Yᴴ * Y = -(sᴴ * (E - E * E) * s) := by
    have h1s : (1 - s) * (1 - s) = 1 - s := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hss]; abel
    have hsEs : s * E * s * E * s = s * E * s := by
      calc s * E * s * E * s = (s * E * s) * (s * E * s) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc s s, hss]
        _ = s * E * s := hP
    have hYH : Yᴴ = s * E * (1 - s) := by
      rw [hY, conjTranspose_mul, conjTranspose_mul, hs, hEH, conjTranspose_sub, conjTranspose_one,
        hs, Matrix.mul_assoc]
    rw [hYH, hY, hs]
    calc s * E * (1 - s) * ((1 - s) * E * s) = s * E * ((1 - s) * (1 - s)) * E * s := by
          simp only [Matrix.mul_assoc]
      _ = s * E * E * s - s * E * s * E * s := by
          rw [h1s]; simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = -(s * (E - E * E) * s) := by
          rw [hsEs]; simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel
  have hpsd1 : (Yᴴ * Y).PosSemidef := posSemidef_conjTranspose_mul_self Y
  have hpsd2 : (-(Yᴴ * Y)).PosSemidef := by
    rw [hYY, neg_neg]; exact (sub_sq_psd E hE hE1).conjTranspose_mul_mul_same s
  exact conjTranspose_mul_self_eq_zero.mp (psd_neg_zero _ hpsd1 hpsd2)


/-! ### The identification `(ℂ⁴ ⊗ K) ⊕ L → ℂ⁵ ⊗ K` -/

/-- `J (i, κ) = (i, κ)` for `i < 4` and `J l = |4⟩ ⊗ c U l`. -/
def Jmap (k l : ℕ) (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) :
    Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ :=
  Matrix.of fun p q => match q with
    | Sum.inl r => if p.1 = r.1.castSucc ∧ p.2 = r.2 then 1 else 0
    | Sum.inr l' => if p.1 = Fin.last 4 then c * U p.2 l' else 0

@[simp] theorem Jmap_inl {k l : ℕ} (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) (i5 : Fin 5) (m : Fin k)
    (r : Fin 4 × Fin k) :
    Jmap k l c U (i5, m) (Sum.inl r) = if i5 = r.1.castSucc ∧ m = r.2 then 1 else 0 := rfl

@[simp] theorem Jmap_inr {k l : ℕ} (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) (i5 : Fin 5) (m : Fin k)
    (l' : Fin l) : Jmap k l c U (i5, m) (Sum.inr l') = if i5 = Fin.last 4 then c * U m l' else 0 := rfl

theorem last4 : Fin.last 4 = (4 : Fin 5) := rfl

@[simp] theorem ne_cs1 (i : Fin 4) : (Fin.last 4 = i.castSucc) = False :=
  propext ⟨fun h => Fin.castSucc_ne_last i h.symm, False.elim⟩
@[simp] theorem ne_cs2 (i : Fin 4) : (i.castSucc = Fin.last 4) = False :=
  propext ⟨fun h => Fin.castSucc_ne_last i h, False.elim⟩
@[simp] theorem ne_cs3 (i : Fin 4) : ((4 : Fin 5) = i.castSucc) = False := ne_cs1 i
@[simp] theorem ne_cs4 (i : Fin 4) : (i.castSucc = (4 : Fin 5)) = False := ne_cs2 i

@[simp] theorem star_ite01 (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem Jmap_isometry {k l : ℕ} (c : ℂ) (hc : star c * c = 1) (U : Matrix (Fin k) (Fin l) ℂ)
    (hU : Uᴴ * U = 1) : (Jmap k l c U)ᴴ * Jmap k l c U = 1 := by
  ext q q'
  simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  rcases q with ⟨i, κ⟩ | l1 <;> rcases q' with ⟨j, κ'⟩ | l2
  · simp only [Jmap_inl, Fin.castSucc_inj, ne_cs1, false_and, if_false, star_ite01,
      Finset.sum_const_zero, add_zero, one_apply, Sum.inl.injEq, Prod.ext_iff, ite_and, mul_ite,
      ite_mul, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases h1 : i = j <;> by_cases h2 : κ = κ' <;> simp [h1, h2, eq_comm]
  · simp [one_apply]
  · simp [one_apply]
  · simp only [Jmap_inr, ne_cs1, if_false, star_zero, zero_mul, Finset.sum_const_zero,
      zero_add, if_true, star_mul', one_apply, Sum.inr.injEq, Fin.castSucc_ne_last]
    have := congrFun (congrFun hU l1) l2
    simp only [mul_apply, conjTranspose_apply, one_apply] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro m _
    linear_combination (star (U m l1) * U m l2) * hc

/-- `(w e₄ᵀ + e₄ wᵀ)` for `w` in the first four coordinates. -/
noncomputable def Ew (w : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => (if j = Fin.last 4 then ((emb5 w i : ℝ) : ℂ) else 0) +
    (if i = Fin.last 4 then ((emb5 w j : ℝ) : ℂ) else 0)

theorem emb5_castSucc (w : Fin 4 → ℝ) (i : Fin 4) : emb5 w i.castSucc = w i := by
  simp [emb5, Fin.castSucc]

theorem emb5_last (w : Fin 4 → ℝ) : emb5 w (Fin.last 4) = 0 := by
  simp [emb5]

theorem Jblock {k l : ℕ} (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hX1 : ∀ i : Fin 4, X i.castSucc (Fin.last 4) = 0) (hX2 : ∀ i : Fin 4, X (Fin.last 4) i.castSucc = 0) :
    Jmap k l c U * (blockOf X : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) =
      (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U := by
  have hX1' : ∀ i : Fin 4, X i.castSucc 4 = 0 := hX1
  have hX2' : ∀ i : Fin 4, X 4 i.castSucc = 0 := hX2
  ext ⟨i5, m⟩ q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]
  rcases q with ⟨i, κ⟩ | l1
  · induction i5 using Fin.lastCases with
    | last =>
      simp [blockOf, last4, hX2', ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Fin.castSucc_inj]
    | cast i' =>
      simp only [blockOf, Jmap_inl, Jmap_inr, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        kroneckerMap_apply, submatrix_apply, one_apply, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, ite_and, Fin.castSucc_inj, ite_mul, mul_ite, one_mul,
        zero_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_ite_irrel, ne_cs2, if_false]
  · induction i5 using Fin.lastCases with
    | last =>
      simp [blockOf, last4, one_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
      ring
    | cast i' =>
      simp [blockOf, ← last4, hX1']

/-- The swap `P_w† [[0, U], [U†, 0]] P_w` in closed form. -/
def Dsw {k l : ℕ} (w : Fin 4 → ℝ) (U : Matrix (Fin k) (Fin l) ℂ) :
    Matrix ((Fin 4 × Fin k) ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ :=
  Matrix.of fun q q' => match q, q' with
    | Sum.inl r, Sum.inr l' => ((w r.1 : ℝ) : ℂ) * U r.2 l'
    | Sum.inr l', Sum.inl r => ((w r.1 : ℝ) : ℂ) * star (U r.2 l')
    | _, _ => 0

theorem Dsw_eq {k l : ℕ} (w : Fin 4 → ℝ) (U : Matrix (Fin k) (Fin l) ℂ) :
    (pairCoord (k := k) (l := l) w)ᴴ * swapBlock U * pairCoord (k := k) (l := l) w = Dsw w U := by
  ext q q'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases q with ⟨i, κ⟩ | l1 <;> rcases q' with ⟨j, κ'⟩ | l2 <;>
    simp [pairCoord, swapBlock, Dsw, Fintype.sum_sum_type, one_apply, conjTranspose_apply,
      Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite] <;> ring

theorem Jswap {k l : ℕ} (c : ℂ) (hc : c * c = 1) (U : Matrix (Fin k) (Fin l) ℂ) (hU : U * Uᴴ = 1)
    (w : Fin 4 → ℝ) :
    Jmap k l c U * Dsw w U = c • ((Ew w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U) := by
  have hU' : ∀ a b : Fin k, ∑ l', U a l' * star (U b l') = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hU a) b
    simpa [mul_apply, conjTranspose_apply, one_apply] using this
  ext ⟨i5, m⟩ q
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, smul_eq_mul]
  rcases q with ⟨i, κ⟩ | l1
  · induction i5 using Fin.lastCases with
    | last =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
      calc ∑ a, c * U m a * (((w i : ℝ) : ℂ) * (starRingEnd ℂ) (U κ a))
          = c * ((w i : ℝ) : ℂ) * ∑ a, U m a * star (U κ a) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            rw [Complex.star_def]; ring
        _ = if m = κ then c * ((w i : ℝ) : ℂ) else 0 := by
            rw [hU' m κ]; split_ifs <;> simp
    | cast i' =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · induction i5 using Fin.lastCases with
    | last =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
      right; left; exact emb5_last w
    | cast i' =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
      linear_combination (-(((w i' : ℝ) : ℂ) * U m l1)) * hc

/-! ### Numerical facts about `A⋆`, `B⋆` -/

/-- `B⋆_yb` as an eighth of an integer matrix. -/
def BIm (y : Fin 3) (b : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => bZ y b i * bZ y b j * mBZ y b

theorem mBZ_mul' : ∀ y b, mBZ y b * nBZ y b = 8 := by decide

theorem cB_sq' (y : Fin 3) (b : Fin 5) : cB y b * cB y b = (mBZ y b : ℝ) / 8 := by
  have h := mBZ_mul' y b
  have hn : (0 : ℝ) ≤ (nBZ y b : ℝ) / 4 := by
    have : (0 : ℤ) ≤ nBZ y b := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    have : (0 : ℝ) ≤ nBZ y b := by exact_mod_cast this
    positivity
  have hr : (mBZ y b : ℝ) * nBZ y b = 8 := by exact_mod_cast h
  have hne : (nBZ y b : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cB
  have e : (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2 * ((Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2) =
      (Real.sqrt ((nBZ y b : ℝ) / 4) * Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 4 := by
    rw [mul_inv]; ring
  rw [e, Real.mul_self_sqrt hn]
  field_simp
  linarith

theorem Bstar_int (y : Fin 3) (b : Fin 5) :
    Bstar y b = (1 / 8 : ℂ) • (BIm y b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Bstar, map_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, BIm, of_apply]
  rw [v_eq]
  have h := cB_sq' y b
  have : cB y b * (bZ y b i : ℝ) * (cB y b * bZ y b j) = (mBZ y b : ℝ) / 8 * (bZ y b i * bZ y b j) := by
    rw [← h]; ring
  simp only []
  rw [this]
  push_cast
  ring

/-- Block-diagonality of a `5 × 5` matrix. -/
def BlockDiag (X : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  (∀ i : Fin 4, X i.castSucc (Fin.last 4) = 0) ∧ (∀ i : Fin 4, X (Fin.last 4) i.castSucc = 0)

theorem blockDiag_int (r : ℂ) (Z : Matrix (Fin 5) (Fin 5) ℤ)
    (h1 : ∀ i : Fin 4, Z i.castSucc (Fin.last 4) = 0) (h2 : ∀ i : Fin 4, Z (Fin.last 4) i.castSucc = 0) :
    BlockDiag (r • Z.map (Int.cast : ℤ → ℂ)) :=
  ⟨fun i => by simp only [Matrix.smul_apply, map_apply, h1 i, Int.cast_zero, smul_zero],
   fun i => by simp only [Matrix.smul_apply, map_apply, h2 i, Int.cast_zero, smul_zero]⟩

theorem Astar_bd (x : Fin 4) (a : Fin 5) (h : x.val ≤ 1 ∨ a.val ≤ 1 ∨ a = 4) : BlockDiag (Astar x a) := by
  rw [Astar_int]
  apply blockDiag_int
  · revert h; revert x a; decide
  · revert h; revert x a; decide

theorem Bstar_bd (y : Fin 3) (b : Fin 5) (h : y = 0 ∨ b = 0 ∨ b = 1 ∨ b = 4) : BlockDiag (Bstar y b) := by
  rw [Bstar_int]
  apply blockDiag_int
  · revert h; revert y b; decide
  · revert h; revert y b; decide

theorem numeric_mul' {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ) (a b c : ℂ) (r : ℤ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc =
      r • Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : Xi 4 4 * Yi 4 4 = r * Zi 4 4)
    (habc : a * b * r = c) :
    (blockOf (a • Xi.map (Int.cast : ℤ → ℂ)) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (b • Yi.map (Int.cast : ℤ → ℂ)) = blockOf (c • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = ((r * Zi (Fin.castSucc i) (Fin.castSucc j) : ℤ) : ℂ) := by exact_mod_cast this
    push_cast at hc
    calc ∑ k, a * (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (b * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ))
        = a * b * ∑ k, (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = c * (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by rw [hc, ← habc]; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((Xi 4 4 * Yi 4 4 : ℤ) : ℂ) = ((r * Zi 4 4 : ℤ) : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← habc]
    linear_combination a * b * hc

theorem sum2_int (x : Fin 4) (a b : Fin 5) :
    Astar x a + Astar x b = (1 / 2 : ℂ) • (AIm x a + AIm x b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar_int, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  push_cast; ring

theorem blockOf_zero' {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    (blockOf (0 : Matrix (Fin 5) (Fin 5) ℂ) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 0 := by
  ext p q; rcases p with ⟨i, a⟩ | l <;> rcases q with ⟨j, b⟩ | l' <;> simp [blockOf]

theorem numeric_mul'' {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ) (a b c : ℂ) (r : ℤ)
    (h4 : r • (Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc) =
      Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : r * (Xi 4 4 * Yi 4 4) = Zi 4 4)
    (habc : a * b = c * r) :
    (blockOf (a • Xi.map (Int.cast : ℤ → ℂ)) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (b • Yi.map (Int.cast : ℤ → ℂ)) = blockOf (c • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((r * ∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = ((Zi (Fin.castSucc i) (Fin.castSucc j) : ℤ) : ℂ) := by exact_mod_cast this
    push_cast at hc
    calc ∑ k, a * (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (b * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ))
        = a * b * ∑ k, (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = c * (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by rw [← hc, habc]; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((r * (Xi 4 4 * Yi 4 4) : ℤ) : ℂ) = ((Zi 4 4 : ℤ) : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← hc]
    linear_combination (↑(Xi 4 4) * ↑(Yi 4 4)) * habc

theorem single_sum {n : Type} [Fintype n] [DecidableEq n] (E : Fin 5 → Matrix n n ℂ) (P : Matrix n n ℂ)
    (s : Fin 5) (hsum : ∑ t, E t = 1) (h1 : E s * P = E s) (h0 : ∀ t, t ≠ s → E t * P = 0) :
    E s = P := by
  have : (∑ t, E t) * P = E s := by
    rw [Finset.sum_mul, Fintype.sum_eq_single s (fun t ht => h0 t ht), h1]
  rw [hsum, Matrix.one_mul] at this
  exact this.symm

section Effects

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem alice_supp1 (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b : Fin 5)
    (hz : ∀ b', b' ≠ b → rawZ x 0 a b' = 0) : At x a * coordProj b = At x a := by
  conv_rhs => rw [← Matrix.mul_one (At x a), ← sum_coordProj, Finset.mul_sum,
    Fintype.sum_eq_single b (fun b' hb => GA H x a b' (lose (hz b' hb)))]

theorem bob_supp2 (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 : Fin 5) (hd : a1 ≠ a2) (hl : ∀ a, a ≠ a1 → a ≠ a2 → rawZ x y a b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2) = Bt y b := by
  rw [blockOf_add, Matrix.mul_add]
  conv_rhs => rw [bob_expand H x y b]
  rw [Fintype.sum_eq_add a1 a2 hd (fun a ha => GB H x y a b (Or.inl hx) (lose (hl a ha.1 ha.2)))]

theorem alice_four (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x = 2 ∨ x = 3) :
    At x 4 = blockOf (Astar x 4) := by
  rcases hx with rfl | rfl
  · have hA : Astar 2 4 = Matrix.single 3 3 (1 : ℂ) := by
      rw [Astar_int]; ext i j; fin_cases i <;> fin_cases j <;> simp [AIm, aZ, mAZ, Matrix.single_apply]
    rw [hA, ← coordProj_eq]
    apply single_sum (At 2) _ 4 (H.sumA 2) (alice_supp1 H 2 4 3 (by decide))
    intro t ht
    apply GA H 2 t 3 (lose _)
    revert t; decide
  · have hA : Astar 3 4 = Matrix.single 1 1 (1 : ℂ) := by
      rw [Astar_int]; ext i j; fin_cases i <;> fin_cases j <;> simp [AIm, aZ, mAZ, Matrix.single_apply]
    rw [hA, ← coordProj_eq]
    apply single_sum (At 3) _ 4 (H.sumA 3) (alice_supp1 H 3 4 1 (by decide))
    intro t ht
    apply GA H 3 t 1 (lose _)
    revert t; decide

end Effects

section Singles

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem bob_single_gen (E : Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ) (hsum : ∑ t, E t = 1)
    (P : Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ) (PP : Matrix (XS kB lB) (XS kB lB) ℂ)
    (hp2 : E 2 * PP = E 2) (hp3 : E 3 * PP = E 3)
    (hs0 : E 0 * P 0 = E 0) (hs1 : E 1 * P 1 = E 1) (hs4 : E 4 * P 4 = E 4)
    (o01 : P 0 * P 1 = 0) (o04 : P 0 * P 4 = 0) (o10 : P 1 * P 0 = 0) (o14 : P 1 * P 4 = 0)
    (o40 : P 4 * P 0 = 0) (o41 : P 4 * P 1 = 0)
    (q0 : PP * P 0 = 0) (q1 : PP * P 1 = 0) (q4 : PP * P 4 = 0) :
    E 0 = P 0 ∧ E 1 = P 1 ∧ E 4 = P 4 := by
  have key : ∀ b t, (b = 0 ∨ b = 1 ∨ b = 4) → t ≠ b → E t * P b = 0 := by
    intro b t hb ht
    have htt : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by clear ht; revert t; decide
    rcases hb with rfl | rfl | rfl <;> rcases htt with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl ht
        | (rw [← hs0, Matrix.mul_assoc]; simp [o01, o04])
        | (rw [← hs1, Matrix.mul_assoc]; simp [o10, o14])
        | (rw [← hs4, Matrix.mul_assoc]; simp [o40, o41])
        | (rw [← hp2, Matrix.mul_assoc]; simp [q0, q1, q4])
        | (rw [← hp3, Matrix.mul_assoc]; simp [q0, q1, q4])
  exact ⟨single_sum E _ 0 hsum hs0 (fun t ht => key 0 t (Or.inl rfl) ht),
    single_sum E _ 1 hsum hs1 (fun t ht => key 1 t (Or.inr (Or.inl rfl)) ht),
    single_sum E _ 4 hsum hs4 (fun t ht => key 4 t (Or.inr (Or.inr rfl)) ht)⟩

theorem zero_blockOf_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi : Matrix (Fin 5) (Fin 5) ℤ) (a b : ℂ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc = 0)
    (h44 : Xi 4 4 * Yi 4 4 = 0) :
    (blockOf (a • Xi.map (Int.cast : ℤ → ℂ)) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (b • Yi.map (Int.cast : ℤ → ℂ)) = 0 := by
  rw [numeric_mul'' Xi Yi 0 a b (a * b) 1 (by rw [one_smul, h4]; rfl) (by rw [h44]; rfl) (by ring)]
  rw [show ((a * b) • (0 : Matrix (Fin 5) (Fin 5) ℤ).map (Int.cast : ℤ → ℂ)) = 0 by ext; simp]
  exact blockOf_zero'

theorem HH_int : HH = (1 / 4 : ℂ) • HZ.map (Int.cast : ℤ → ℂ) := rfl
theorem KK_int : KK = (1 / 4 : ℂ) • KZ.map (Int.cast : ℤ → ℂ) := rfl

theorem bob_singles1 (H : CoordHyp At Bt η ϕ) :
    Bt 1 0 = blockOf (Bstar 1 0) ∧ Bt 1 1 = blockOf (Bstar 1 1) ∧ Bt 1 4 = blockOf (Bstar 1 4) := by
  obtain ⟨hp2, hp3, -⟩ := pairB1 H
  have pr : ∀ (a1 a2 a3 a4 b : Fin 5),
      2 • ((AIm 0 a1 + AIm 0 a2).submatrix Fin.castSucc Fin.castSucc *
        (AIm 1 a3 + AIm 1 a4).submatrix Fin.castSucc Fin.castSucc) = (BIm 1 b).submatrix Fin.castSucc Fin.castSucc →
      2 * ((AIm 0 a1 + AIm 0 a2) 4 4 * (AIm 1 a3 + AIm 1 a4) 4 4) = BIm 1 b 4 4 →
      (blockOf (Astar 0 a1 + Astar 0 a2) : Matrix (XS kB lB) (XS kB lB) ℂ) *
        blockOf (Astar 1 a3 + Astar 1 a4) = blockOf (Bstar 1 b) := by
    intro a1 a2 a3 a4 b h4 h44
    rw [sum2_int, sum2_int, Bstar_int]
    exact numeric_mul'' _ _ _ _ _ _ 2 h4 h44 (by norm_num)
  have s0 : Bt 1 0 * blockOf (Bstar 1 0) = Bt 1 0 := by
    rw [← pr 1 2 2 3 0 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 1 0 1 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 1 0 2 3 (by decide) (by decide)]
  have s1 : Bt 1 1 * blockOf (Bstar 1 1) = Bt 1 1 := by
    rw [← pr 1 2 1 4 1 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 1 1 1 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 1 1 1 4 (by decide) (by decide)]
  have s4 : Bt 1 4 * blockOf (Bstar 1 4) = Bt 1 4 := by
    rw [← pr 0 3 1 4 4 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 1 4 0 3 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 1 4 1 4 (by decide) (by decide)]
  have o : ∀ t b : Fin 5, (BIm 1 t).submatrix Fin.castSucc Fin.castSucc *
      (BIm 1 b).submatrix Fin.castSucc Fin.castSucc = 0 → BIm 1 t 4 4 * BIm 1 b 4 4 = 0 →
      (blockOf (Bstar 1 t) : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 1 b) = 0 := by
    intro t b h4 h44; rw [Bstar_int, Bstar_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  have q : ∀ b : Fin 5, HZ.submatrix Fin.castSucc Fin.castSucc *
      (BIm 1 b).submatrix Fin.castSucc Fin.castSucc = 0 → HZ 4 4 * BIm 1 b 4 4 = 0 →
      (blockOf HH : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 1 b) = 0 := by
    intro b h4 h44; rw [Bstar_int, HH_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  exact bob_single_gen (Bt 1) (H.sumB 1) (fun b => blockOf (Bstar 1 b)) (blockOf HH) hp2 hp3 s0 s1 s4
    (o 0 1 (by decide) (by decide)) (o 0 4 (by decide) (by decide)) (o 1 0 (by decide) (by decide))
    (o 1 4 (by decide) (by decide)) (o 4 0 (by decide) (by decide)) (o 4 1 (by decide) (by decide))
    (q 0 (by decide) (by decide)) (q 1 (by decide) (by decide)) (q 4 (by decide) (by decide))

theorem bob_singles2 (H : CoordHyp At Bt η ϕ) :
    Bt 2 0 = blockOf (Bstar 2 0) ∧ Bt 2 1 = blockOf (Bstar 2 1) ∧ Bt 2 4 = blockOf (Bstar 2 4) := by
  obtain ⟨hp2, hp3, -⟩ := pairB2 H
  have pr : ∀ (a1 a2 a3 a4 b : Fin 5),
      2 • ((AIm 0 a1 + AIm 0 a2).submatrix Fin.castSucc Fin.castSucc *
        (AIm 1 a3 + AIm 1 a4).submatrix Fin.castSucc Fin.castSucc) = (BIm 2 b).submatrix Fin.castSucc Fin.castSucc →
      2 * ((AIm 0 a1 + AIm 0 a2) 4 4 * (AIm 1 a3 + AIm 1 a4) 4 4) = BIm 2 b 4 4 →
      (blockOf (Astar 0 a1 + Astar 0 a2) : Matrix (XS kB lB) (XS kB lB) ℂ) *
        blockOf (Astar 1 a3 + Astar 1 a4) = blockOf (Bstar 2 b) := by
    intro a1 a2 a3 a4 b h4 h44
    rw [sum2_int, sum2_int, Bstar_int]
    exact numeric_mul'' _ _ _ _ _ _ 2 h4 h44 (by norm_num)
  have s0 : Bt 2 0 * blockOf (Bstar 2 0) = Bt 2 0 := by
    rw [← pr 0 2 2 4 0 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 2 0 0 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 2 0 2 4 (by decide) (by decide)]
  have s1 : Bt 2 1 * blockOf (Bstar 2 1) = Bt 2 1 := by
    rw [← pr 1 3 2 4 1 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 2 1 1 3 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 2 1 2 4 (by decide) (by decide)]
  have s4 : Bt 2 4 * blockOf (Bstar 2 4) = Bt 2 4 := by
    rw [← pr 0 2 1 3 4 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 2 4 0 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 2 4 1 3 (by decide) (by decide)]
  have o : ∀ t b : Fin 5, (BIm 2 t).submatrix Fin.castSucc Fin.castSucc *
      (BIm 2 b).submatrix Fin.castSucc Fin.castSucc = 0 → BIm 2 t 4 4 * BIm 2 b 4 4 = 0 →
      (blockOf (Bstar 2 t) : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 2 b) = 0 := by
    intro t b h4 h44; rw [Bstar_int, Bstar_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  have q : ∀ b : Fin 5, KZ.submatrix Fin.castSucc Fin.castSucc *
      (BIm 2 b).submatrix Fin.castSucc Fin.castSucc = 0 → KZ 4 4 * BIm 2 b 4 4 = 0 →
      (blockOf KK : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 2 b) = 0 := by
    intro b h4 h44; rw [Bstar_int, KK_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  exact bob_single_gen (Bt 2) (H.sumB 2) (fun b => blockOf (Bstar 2 b)) (blockOf KK) hp2 hp3 s0 s1 s4
    (o 0 1 (by decide) (by decide)) (o 0 4 (by decide) (by decide)) (o 1 0 (by decide) (by decide))
    (o 1 4 (by decide) (by decide)) (o 4 0 (by decide) (by decide)) (o 4 1 (by decide) (by decide))
    (q 0 (by decide) (by decide)) (q 1 (by decide) (by decide)) (q 4 (by decide) (by decide))

end Singles

/-! ### The pair effects in the extracted coordinates -/

theorem emb5_hv : ∀ i : Fin 5, emb5 hv i = (hZ i : ℝ) / 2 := by
  intro i; fin_cases i
  · show hv 0 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show hv 1 = _; show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show hv 2 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show hv 3 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (0 : ℝ) = ((0 : ℤ) : ℝ) / 2; norm_num

theorem emb5_kv : ∀ i : Fin 5, emb5 kv i = (kZ i : ℝ) / 2 := by
  intro i; fin_cases i
  · show kv 0 = _; show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show kv 1 = _; show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show kv 2 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show kv 3 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (0 : ℝ) = ((0 : ℤ) : ℝ) / 2; norm_num

theorem emb5_e4 (k : Fin 4) : ∀ i : Fin 5, emb5 (e4 k) i = if i = k.castSucc then 1 else 0 := by
  intro i
  fin_cases k <;> fin_cases i <;> simp [emb5, e4, Pi.single_apply] <;> decide

theorem num_A23 : Astar 2 3 = (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 4 4 1 + Ew (e4 0)) ∧
    Astar 2 2 = (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 4 4 1 - Ew (e4 0)) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Astar_int]; ext i j
    simp only [Ew, emb5_e4, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp [last4, AIm, aZ, mAZ] <;> norm_num

theorem num_A33 : Astar 3 3 = (1 / 2 : ℂ) • (Matrix.single 2 2 1 + Matrix.single 4 4 1 + Ew (e4 2)) ∧
    Astar 3 2 = (1 / 2 : ℂ) • (Matrix.single 2 2 1 + Matrix.single 4 4 1 - Ew (e4 2)) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Astar_int]; ext i j
    simp only [Ew, emb5_e4, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp [last4, AIm, aZ, mAZ] <;> norm_num

theorem num_B13 : Bstar 1 3 = (1 / 2 : ℂ) • (HH - Ew hv) ∧ Bstar 1 2 = (1 / 2 : ℂ) • (HH + Ew hv) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Bstar_int]; ext i j
    simp only [Ew, emb5_hv, HH, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [last4, BIm, bZ, mBZ, HZ, hZ] <;> norm_num

theorem num_B23 : Bstar 2 3 = (1 / 2 : ℂ) • (KK - Ew kv) ∧ Bstar 2 2 = (1 / 2 : ℂ) • (KK + Ew kv) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Bstar_int]; ext i j
    simp only [Ew, emb5_kv, KK, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [last4, BIm, bZ, mBZ, KZ, kZ] <;> norm_num

theorem kron_one_lin {k : ℕ} (a : ℂ) (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    (a • (X + Y)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) = a • (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) +
      Y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [smul_kronecker, add_kronecker]

theorem sub_kron {k : ℕ} (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    (A - B) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) = A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) -
      B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [sub_mul]

theorem J_pair {k l : ℕ} (c : ℂ) (hc : c * c = 1) (U : Matrix (Fin k) (Fin l) ℂ) (hU : U * Uᴴ = 1)
    (w : Fin 4 → ℝ) (P5 : Matrix (Fin 5) (Fin 5) ℂ) (hbd : BlockDiag P5)
    (E2 E3 : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (hsum : E2 + E3 = blockOf P5) (hdiff : E3 - E2 = Dsw w U) :
    Jmap k l c U * E3 = (((1 / 2 : ℂ) • (P5 + c • Ew w)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U ∧
    Jmap k l c U * E2 = (((1 / 2 : ℂ) • (P5 - c • Ew w)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U := by
  have hE3 : E3 = (1 / 2 : ℂ) • (blockOf P5 + Dsw w U) := by
    rw [← hsum, ← hdiff]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hE2 : E2 = (1 / 2 : ℂ) • (blockOf P5 - Dsw w U) := by
    rw [← hsum, ← hdiff]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hB := Jblock c U P5 hbd.1 hbd.2
  have hS := Jswap c hc U hU w
  constructor
  · rw [hE3, Matrix.mul_smul, Matrix.mul_add, hB, hS, smul_kronecker, add_kronecker, smul_kronecker,
      Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  · rw [hE2, Matrix.mul_smul, Matrix.mul_sub, hB, hS, smul_kronecker, sub_kron, smul_kronecker,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul]

section Intertwine

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem cP_eq2 (i j : Fin 5) :
    (coordProj i + coordProj j : Matrix (XS kA lA) (XS kA lA) ℂ) =
      blockOf (Matrix.single i i 1 + Matrix.single j j 1) := by
  rw [blockOf_add]; rfl

theorem bd_single2 (i j : Fin 5) (hi : i = 0 ∨ i = 2) :
    BlockDiag (Matrix.single i i (1 : ℂ) + Matrix.single 4 4 1) := by
  rcases hi with rfl | rfl <;> constructor <;> intro t <;> fin_cases t <;>
    simp [Matrix.single_apply, last4]

theorem alice_int (H : CoordHyp At Bt η ϕ) (UA : Matrix (Fin kA) (Fin lA) ℂ) (hUA : UA * UAᴴ = 1)
    (hdA2 : At 2 3 - At 2 2 = Dsw (e4 0) UA) (hdA3 : At 3 3 - At 3 2 = Dsw (e4 2) UA)
    (x : Fin 4) (a : Fin 5) :
    Jmap kA lA 1 UA * At x a = (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ)) * Jmap kA lA 1 UA := by
  by_cases hk : x.val ≤ 1 ∨ a.val ≤ 1
  · rw [H.knownA x a hk]
    have hbd := Astar_bd x a (by tauto)
    exact Jblock 1 UA _ hbd.1 hbd.2
  · have hx : x = 2 ∨ x = 3 := by revert hk; revert x a; decide
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by revert hk; revert x a; decide
    rcases ha with rfl | rfl | rfl
    · rcases hx with rfl | rfl
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 0) _ (bd_single2 0 4 (Or.inl rfl)) (At 2 2) (At 2 3)
          (by rw [(pairA2 H).2.2, cP_eq2]) hdA2).2
        rw [h, num_A23.2, one_smul]
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 2) _ (bd_single2 2 4 (Or.inr rfl)) (At 3 2) (At 3 3)
          (by rw [(pairA3 H).2.2, cP_eq2]) hdA3).2
        rw [h, num_A33.2, one_smul]
    · rcases hx with rfl | rfl
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 0) _ (bd_single2 0 4 (Or.inl rfl)) (At 2 2) (At 2 3)
          (by rw [(pairA2 H).2.2, cP_eq2]) hdA2).1
        rw [h, num_A23.1, one_smul]
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 2) _ (bd_single2 2 4 (Or.inr rfl)) (At 3 2) (At 3 3)
          (by rw [(pairA3 H).2.2, cP_eq2]) hdA3).1
        rw [h, num_A33.1, one_smul]
    · rw [alice_four H x hx]
      have hbd := Astar_bd x 4 (Or.inr (Or.inr rfl))
      exact Jblock 1 UA _ hbd.1 hbd.2

theorem Bstar_zero (b : Fin 5) : Bstar 0 b = Matrix.single b b 1 := by
  have hI0 : ∀ b i j : Fin 5, bZ 0 b i * bZ 0 b j * mBZ 0 b = if b = i ∧ b = j then (8 : ℤ) else 0 := by
    decide
  have hI : ∀ b i j : Fin 5, BIm 0 b i j = if b = i ∧ b = j then (8 : ℤ) else 0 := fun b i j => hI0 b i j
  rw [Bstar_int]; ext i j
  simp only [Matrix.smul_apply, map_apply, hI, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem bob_int (H : CoordHyp At Bt η ϕ) (UB : Matrix (Fin kB) (Fin lB) ℂ) (hUB : UB * UBᴴ = 1)
    (hdB1 : Bt 1 3 - Bt 1 2 = Dsw hv UB) (hdB2 : Bt 2 3 - Bt 2 2 = Dsw kv UB)
    (y : Fin 3) (b : Fin 5) :
    Jmap kB lB (-1) UB * Bt y b = (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) * Jmap kB lB (-1) UB := by
  have hc : (-1 : ℂ) * (-1) = 1 := by norm_num
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by revert b; decide
  rcases hy with rfl | rfl | rfl
  · rw [H.knownB b, coordProj_eq, ← Bstar_zero]
    have hbd := Bstar_bd 0 b (Or.inl rfl)
    exact Jblock (-1) UB _ hbd.1 hbd.2
  · obtain ⟨h0, h1, h4⟩ := bob_singles1 H
    have hHH : BlockDiag HH := by rw [HH_int]; exact blockDiag_int _ _ (by decide) (by decide)
    have hp := J_pair (-1) hc UB hUB hv HH hHH (Bt 1 2) (Bt 1 3) (pairB1 H).2.2 hdB1
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [h0]; have hbd := Bstar_bd 1 0 (Or.inr (Or.inl rfl)); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [h1]; have hbd := Bstar_bd 1 1 (Or.inr (Or.inr (Or.inl rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [hp.2, num_B13.2]; congr 3; ext i j; simp [Matrix.smul_apply]
    · rw [hp.1, num_B13.1]; congr 3; ext i j; simp [Matrix.smul_apply]; ring
    · rw [h4]; have hbd := Bstar_bd 1 4 (Or.inr (Or.inr (Or.inr rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2
  · obtain ⟨h0, h1, h4⟩ := bob_singles2 H
    have hKK : BlockDiag KK := by rw [KK_int]; exact blockDiag_int _ _ (by decide) (by decide)
    have hp := J_pair (-1) hc UB hUB kv KK hKK (Bt 2 2) (Bt 2 3) (pairB2 H).2.2 hdB2
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [h0]; have hbd := Bstar_bd 2 0 (Or.inr (Or.inl rfl)); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [h1]; have hbd := Bstar_bd 2 1 (Or.inr (Or.inr (Or.inl rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [hp.2, num_B23.2]; congr 3; ext i j; simp [Matrix.smul_apply]
    · rw [hp.1, num_B23.1]; congr 3; ext i j; simp [Matrix.smul_apply]; ring
    · rw [h4]; have hbd := Bstar_bd 2 4 (Or.inr (Or.inr (Or.inr rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2

end Intertwine

/-! ### Imported tools from Corollary 2.4 -/

/-- The diagonal of `D` as a function. -/
def dval : Fin 5 → ℝ := ![2, 2, 2, 2, 1]

theorem psiStar_apply (i j : Fin 5) :
    psiStar (i, j) = if i = j then ((dval i / Real.sqrt 17 : ℝ) : ℂ) else 0 := by
  unfold psiStar
  by_cases h : i = j
  · subst h
    simp only [if_true]
    congr 2
    fin_cases i <;> simp [dval]
  · simp [h]

theorem star_psiStar : star psiStar = psiStar := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Pi.star_apply, psiStar_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

theorem wip_eq (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = ∑ k, u x a k * dval k * v y b k := by
  unfold wip Dmat
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  have : (![2, 2, 2, 2, 1] : Fin 5 → ℝ) k = dval k := rfl
  rw [this]; ring

/-- `(A⋆ ⊗ B⋆) ψ⋆ = (u_xaᵀ D v_yb / √17) (u_xa ⊗ v_yb)`. -/
theorem ideal_mulVec (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    (Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar =
      fun p => (((u x a p.1 * v y b p.2) * (wip x y a b / Real.sqrt 17) : ℝ) : ℂ) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Astar, Bstar, map_apply,
    vecMulVec_apply]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [wip_eq, Finset.sum_div, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, f ⊗ g⟩ = Σ_k f_k D_kk g_k / √17` for real `f, g`. -/
theorem psiStar_dot_tensor (f g : Fin 5 → ℝ) (c : ℝ) :
    star psiStar ⬝ᵥ (fun p : Fin 5 × Fin 5 => (((f p.1 * g p.2) * c : ℝ) : ℂ)) =
      (((∑ k, f k * dval k * g k) / Real.sqrt 17 * c : ℝ) : ℂ) := by
  rw [star_psiStar]
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_div, Finset.sum_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, (A⋆_xa ⊗ B⋆_yb) ψ⋆⟩ = p⋆(a, b | x, y)`. -/
theorem ideal_expectation (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    star psiStar ⬝ᵥ ((Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar) = ((pStar x y a b : ℝ) : ℂ) := by
  rw [ideal_mulVec, psiStar_dot_tensor, ← wip_eq]
  congr 1
  unfold pStar
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 17 ≠ 0 := by positivity
  field_simp
  rw [h17]

open scoped ComplexOrder MatrixOrder in
theorem exists_purification {P : Type} [Fintype P] [DecidableEq P]
    (ρ : Matrix P P ℂ) (hρ : ρ.PosSemidef) :
    ∃ Ω : P × P → ℂ, WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) = ρ := by
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  refine ⟨fun q => star (K q.2 q.1), ?_⟩
  unfold WildeQIT.partialTraceRight
  ext p p'
  rw [hK]
  simp only [of_apply, vecMulVec_apply, Pi.star_apply, star_star, mul_apply, star_eq_conjTranspose,
    conjTranspose_apply]

def tensorGen {κA κB ιE : Type} (φ : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    ((Fin 5 × κA) × (Fin 5 × κB)) × ιE → ℂ :=
  fun p => φ (p.1.1.1, p.1.2.1) * χ ((p.1.1.2, p.1.2.2), p.2)

theorem jointOp_tensorGen {κA κB ιE : Type} [Fintype κA] [DecidableEq κA] [Fintype κB]
    [DecidableEq κB] [Fintype ιE] [DecidableEq ιE]
    (X Y : Matrix (Fin 5) (Fin 5) ℂ) (φ : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    jointOp (X ⊗ₖ (1 : Matrix κA κA ℂ)) (Y ⊗ₖ (1 : Matrix κB κB ℂ)) *ᵥ tensorGen φ χ =
      tensorGen ((X ⊗ₖ Y) *ᵥ φ) χ := by
  funext p
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, e⟩ := p
  simp only [jointOp, tensorGen, mulVec, dotProduct, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro j' _
  ring

theorem tensorPsi_eq {κA κB ιE : Type} (χ : (κA × κB) × ιE → ℂ) :
    tensorPsi χ = tensorGen psiStar χ := rfl

theorem tensorGen_inner {κA κB ιE : Type} [Fintype κA] [Fintype κB] [Fintype ιE]
    (φ φ' : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    star (tensorGen φ χ) ⬝ᵥ tensorGen φ' χ = (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ) := by
  have h1 : (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ) =
      ∑ q : (Fin 5 × Fin 5) × ((κA × κB) × ιE),
        star (φ q.1) * φ' q.1 * (star (χ q.2) * χ q.2) := by
    simp only [dotProduct, Pi.star_apply]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [h1]
  let e : ((Fin 5 × κA) × (Fin 5 × κB)) × ιE ≃ (Fin 5 × Fin 5) × ((κA × κB) × ιE) :=
    (Equiv.prodCongr (Equiv.prodProdProdComm (Fin 5) κA (Fin 5) κB) (Equiv.refl ιE)).trans
      (Equiv.prodAssoc _ _ _)
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, c⟩ := q
  simp only [tensorGen, Pi.star_apply, star_mul', e, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodProdProdComm_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map]
  ring

theorem star_dot_self_of_vnorm {n : Type} [Fintype n] (χ : n → ℂ) (h : vnorm χ = 1) :
    star χ ⬝ᵥ χ = 1 := by
  unfold vnorm at h
  have hs : ∑ i, ‖χ i‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ‖χ i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    have := Real.sq_sqrt h0
    rw [h] at this
    linarith
  have : star χ ⬝ᵥ χ = ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  rw [this, hs]; simp

/-- An isometry preserves inner products. -/
theorem isometry_inner {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (a b : n → ℂ) :
    star (W *ᵥ a) ⬝ᵥ (W *ᵥ b) = star a ⬝ᵥ b := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec]

/-- `W_A ⊗ W_B ⊗ I_E` is an isometry. -/
theorem extractionMap_isometry {ιA ιB κA κB ιE : Type} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype κA] [Fintype κB] [Fintype ιE] [DecidableEq ιE]
    (WA : Matrix (Fin 5 × κA) ιA ℂ) (WB : Matrix (Fin 5 × κB) ιB ℂ)
    (hA : IsIsometry WA) (hB : IsIsometry WB) :
    (extractionMap ιE WA WB)ᴴ * extractionMap ιE WA WB = 1 := by
  unfold extractionMap
  unfold IsIsometry at hA hB
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, hA, hB, conjTranspose_one, one_mul, one_kronecker_one,
    one_kronecker_one]


/-! ### The local isometries -/

/-- `ι : ℂ^k → ℂ^{k+n}` (first coordinates). -/
def iota (k n : ℕ) : Matrix (Fin (k + n)) (Fin k) ℂ :=
  Matrix.of fun m κ => if m = Fin.castAdd n κ then 1 else 0

/-- The complement embedding `a ↦ |0⟩ ⊗ |k + e(a)⟩`. -/
def E2mat {ι : Type} [Fintype ι] (k n : ℕ) (e : ι ≃ Fin n) : Matrix (Fin 5 × Fin (k + n)) ι ℂ :=
  Matrix.of fun p a => if p.1 = 0 ∧ p.2 = Fin.natAdd k (e a) then 1 else 0

/-- The local isometry `W = (1 ⊗ ι) J C + E₂ (1 − s)`. -/
def Wmat {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ} (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ) (s : Matrix ι ι ℂ) (e : ι ≃ Fin n) :
    Matrix (Fin 5 × Fin (k + n)) ι ℂ :=
  ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C + E2mat k n e * (1 - s)

theorem iota_iso (k n : ℕ) : (iota k n)ᴴ * iota k n = 1 := by
  ext a b
  simp only [iota, mul_apply, conjTranspose_apply, of_apply, star_ite01, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply, Fin.castAdd_inj, eq_comm]

theorem iota_E2 {ι : Type} [Fintype ι] (k n : ℕ) (e : ι ≃ Fin n) :
    ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * E2mat k n e = 0 := by
  ext ⟨i, κ⟩ a
  simp only [mul_apply, conjTranspose_apply, kroneckerMap_apply, iota, E2mat, of_apply, one_apply,
    Fintype.sum_prod_type, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro i' _
  apply Finset.sum_eq_zero; intro m _
  by_cases h1 : m = Fin.castAdd n κ
  · subst h1
    have : ¬ (Fin.castAdd n κ = Fin.natAdd k (e a)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [this]
  · simp [h1]

theorem E2_iso {ι : Type} [Fintype ι] [DecidableEq ι] (k n : ℕ) (e : ι ≃ Fin n) :
    (E2mat k n e)ᴴ * E2mat k n e = 1 := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, E2mat, of_apply, star_ite01, Fintype.sum_prod_type,
    ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply,
    Fin.natAdd_inj, e.apply_eq_iff_eq, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem Wmat_iso {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (hJ : Jᴴ * J = 1)
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ) (s : Matrix ι ι ℂ) (hC : Cᴴ * C = s)
    (hs : sᴴ = s) (hss : s * s = s) (e : ι ≃ Fin n) :
    (Wmat J C s e)ᴴ * Wmat J C s e = 1 := by
  have h1 : ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, iota_iso,
      one_kronecker_one]
  have h2 := iota_E2 k n e
  have h2' : (E2mat k n e)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) = 0 := by
    rw [← conjTranspose_conjTranspose ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n), ← conjTranspose_mul, h2,
      conjTranspose_zero]
  have h3 := E2_iso k n e
  have h1s : (1 - s)ᴴ = 1 - s := by rw [conjTranspose_sub, conjTranspose_one, hs]
  have h1s2 : (1 - s) * (1 - s) = 1 - s := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hss]; abel
  unfold Wmat
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, h1s]
  simp only [Matrix.add_mul, Matrix.mul_add]
  have e1 : Cᴴ * (Jᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ) *
      (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C) = s := by
    calc _ = Cᴴ * (Jᴴ * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)) * J) * C := by
          simp only [Matrix.mul_assoc]
      _ = s := by rw [h1, Matrix.mul_one, hJ, Matrix.mul_one, hC]
  have e2 : Cᴴ * (Jᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ) * (E2mat k n e * (1 - s)) = 0 := by
    calc _ = Cᴴ * (Jᴴ * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * E2mat k n e)) * (1 - s) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2]; simp
  have e3 : (1 - s) * (E2mat k n e)ᴴ * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C) = 0 := by
    calc _ = (1 - s) * ((E2mat k n e)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)) * J * C := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2']; simp
  have e4 : (1 - s) * (E2mat k n e)ᴴ * (E2mat k n e * (1 - s)) = 1 - s := by
    calc _ = (1 - s) * ((E2mat k n e)ᴴ * E2mat k n e) * (1 - s) := by simp only [Matrix.mul_assoc]
      _ = 1 - s := by rw [h3, Matrix.mul_one, h1s2]
  rw [e1, e2, e3, e4]; abel

/-! ### Extracted vectors -/

theorem kron_iota_tensorGen {kA kA' kB kB' ιE : Type} [Fintype kA] [Fintype kB] [Fintype ιE] [DecidableEq ιE]
    (P : Matrix kA' kA ℂ) (Q : Matrix kB' kB ℂ) (φ : Fin 5 × Fin 5 → ℂ) (χ : (kA × kB) × ιE → ℂ) :
    ((((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ P) ⊗ₖ ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ Q)) ⊗ₖ
        (1 : Matrix ιE ιE ℂ)) *ᵥ tensorGen φ χ =
      tensorGen φ (((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ χ) := by
  funext ⟨⟨⟨i, m⟩, ⟨j, m'⟩⟩, e⟩
  rw [kron3_apply]
  simp only [tensorGen, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro κ _
  apply Finset.sum_congr rfl; intro κ' _
  ring

theorem psiStar_cs (i j : Fin 4) :
    psiStar (i.castSucc, j.castSucc) = if i = j then ((2 / Real.sqrt 17 : ℝ) : ℂ) else 0 := by
  rw [psiStar_apply]
  by_cases h : i = j
  · subst h; simp only [if_true]; congr 2; fin_cases i <;> rfl
  · simp [h, Fin.castSucc_inj]

theorem psiStar_last : psiStar (Fin.last 4, Fin.last 4) = ((1 / Real.sqrt 17 : ℝ) : ℂ) := by
  rw [psiStar_apply]; simp only [if_true]; rfl

theorem psiStar_mixed1 (i : Fin 4) : psiStar (i.castSucc, Fin.last 4) = 0 := by
  rw [psiStar_apply]; simp

theorem psiStar_mixed2 (i : Fin 4) : psiStar (Fin.last 4, i.castSucc) = 0 := by
  rw [psiStar_apply]; simp

theorem JJ_c3vec {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (hamp : ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η) :
    ((Jmap kA lA 1 UA ⊗ₖ Jmap kB lB (-1) UB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ =
      tensorGen psiStar (((Real.sqrt 17 / 2 : ℝ) : ℂ) • η) := by
  have h17 : (Real.sqrt 17 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 17 := by positivity
    exact_mod_cast this.ne'
  funext ⟨⟨⟨i5, κ⟩, ⟨j5, κ'⟩⟩, e⟩
  rw [kron3_apply]
  simp only [tensorGen, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
  induction i5 using Fin.lastCases with
  | last =>
    induction j5 using Fin.lastCases with
    | last =>
      have := congrFun hamp ((κ, κ'), e)
      rw [kron3_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.neg_apply] at this
      simp only [Jmap_inl, Jmap_inr, ne_cs1, false_and, if_false, zero_mul, Finset.sum_const_zero,
        zero_add, if_true, c3vec, mul_zero, add_zero, psiStar_last]
      calc ∑ x, ∑ y, 1 * UA κ x * (-1 * UB κ' y) * ϕ ((x, y), e)
          = ∑ x, ∑ y, UA κ x * -UB κ' y * ϕ ((x, y), e) := by
            apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
        _ = 1 / 2 * η ((κ, κ'), e) := this
        _ = _ := by push_cast; field_simp
    | cast j =>
      simp [c3vec, psiStar_mixed2]
      left; exact psiStar_mixed2 j
  | cast i =>
    induction j5 using Fin.lastCases with
    | last =>
      simp [c3vec, psiStar_mixed1]
      left; exact psiStar_mixed1 i
    | cast j =>
      simp only [Jmap_inl, Jmap_inr, ne_cs2, if_false, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, c3vec, Fin.castSucc_inj, psiStar_cs]
      by_cases h : i = j
      · subst h
        simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, if_true,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel,
          Finset.sum_const_zero, eq_comm]
        simp
        push_cast; field_simp
      · simp [h, ite_and]

/-! ### Transferring the C.1/C.2 structure to every purification -/

theorem sum_single {P : Type} [Fintype P] [DecidableEq P] (x : P) (v : P → ℂ) :
    ∑ y, (Pi.single x (1 : ℂ) : P → ℂ) y * v y = v x := by
  simp [Pi.single_apply]

theorem c3_transfer {kA lA kB lB : ℕ} {E0 E : Type} [Fintype E0] [Fintype E]
    (Ω0' : (XS kA lA × XS kB lB) × E0 → ℂ) (Ω' : (XS kA lA × XS kB lB) × E → ℂ)
    (hρ : WildeQIT.partialTraceRight (vecMulVec Ω0' (star Ω0')) =
      WildeQIT.partialTraceRight (vecMulVec Ω' (star Ω')))
    (η0 : (Fin kA × Fin kB) × E0 → ℂ) (ϕ0 : (Fin lA × Fin lB) × E0 → ℂ) (h0 : Ω0' = c3vec η0 ϕ0)
    (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ) [DecidableEq E0] [DecidableEq E]
    (hamp0 : ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix E0 E0 ℂ)) *ᵥ ϕ0 = (1 / 2 : ℂ) • η0) :
    Ω' = c3vec (fun z : (Fin kA × Fin kB) × E => Ω' ((Sum.inl (0, z.1.1), Sum.inl (0, z.1.2)), z.2))
      (fun z : (Fin lA × Fin lB) × E => Ω' ((Sum.inr z.1.1, Sum.inr z.1.2), z.2)) ∧
    ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ
      (fun z : (Fin lA × Fin lB) × E => Ω' ((Sum.inr z.1.1, Sum.inr z.1.2), z.2)) =
      (1 / 2 : ℂ) • (fun z : (Fin kA × Fin kB) × E => Ω' ((Sum.inl (0, z.1.1), Sum.inl (0, z.1.2)), z.2)) := by
  -- single entries vanish
  have hzero : ∀ x, (∀ e0, Ω0' (x, e0) = 0) → ∀ e, Ω' (x, e) = 0 := by
    intro x hx e
    have := transfer Ω0' Ω' hρ (Pi.single x 1) (fun e0 => by rw [sum_single]; exact hx e0) e
    rwa [sum_single] at this
  have hequal : ∀ x y, (∀ e0, Ω0' (x, e0) = Ω0' (y, e0)) → ∀ e, Ω' (x, e) = Ω' (y, e) := by
    intro x y hxy e
    have := transfer Ω0' Ω' hρ (Pi.single x 1 - Pi.single y 1) (fun e0 => by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single]; rw [hxy, sub_self]) e
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single] at this
    exact sub_eq_zero.mp this
  constructor
  · funext ⟨⟨p, q⟩, e⟩
    rcases p with ⟨i, κ⟩ | l <;> rcases q with ⟨j, κ'⟩ | l'
    · by_cases hij : i = j
      · subst hij
        simp only [c3vec, if_true]
        exact hequal _ _ (fun e0 => by rw [h0]; simp [c3vec]) e
      · simp only [c3vec, hij, if_false]
        exact hzero _ (fun e0 => by rw [h0]; simp [c3vec, hij]) e
    · simp only [c3vec]; exact hzero _ (fun e0 => by rw [h0]; simp [c3vec]) e
    · simp only [c3vec]; exact hzero _ (fun e0 => by rw [h0]; simp [c3vec]) e
    · simp only [c3vec]
  · funext ⟨⟨κ, κ'⟩, e⟩
    rw [kron3_apply, Pi.smul_apply, smul_eq_mul]
    let f : XS kA lA × XS kB lB → ℂ := fun z => (match z with
      | (Sum.inr l, Sum.inr l') => UA κ l * (-UB) κ' l'
      | _ => 0) - (1 / 2 : ℂ) * (Pi.single (Sum.inl (0, κ), Sum.inl (0, κ')) (1 : ℂ) :
        XS kA lA × XS kB lB → ℂ) z
    have hf : ∀ {E1 : Type} [Fintype E1] (W : (XS kA lA × XS kB lB) × E1 → ℂ) (e1 : E1),
        ∑ z, f z * W (z, e1) = (∑ l, ∑ l', UA κ l * (-UB) κ' l' * W ((Sum.inr l, Sum.inr l'), e1)) -
          1 / 2 * W ((Sum.inl (0, κ), Sum.inl (0, κ')), e1) := by
      intro E1 _ W e1
      simp only [f, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
        simp only [Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      · rw [show ∑ z, 1 / 2 * (Pi.single (Sum.inl (0, κ), Sum.inl (0, κ')) (1 : ℂ) :
            XS kA lA × XS kB lB → ℂ) z * W (z, e1) = 1 / 2 * ∑ z, (Pi.single (Sum.inl (0, κ),
            Sum.inl (0, κ')) (1 : ℂ) : XS kA lA × XS kB lB → ℂ) z * W (z, e1) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring, sum_single]
    have := transfer Ω0' Ω' hρ f (fun e0 => by
      rw [hf, h0]
      have h1 := congrFun hamp0 ((κ, κ'), e0)
      rw [kron3_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [c3vec, if_true]
      rw [h1, sub_self]) e
    rw [hf, sub_eq_zero] at this
    exact this

theorem herm_partialTrace {ιA ιB : Type} [Fintype ιB] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hρ : ρᴴ = ρ) : (WildeQIT.partialTraceRight ρ)ᴴ = WildeQIT.partialTraceRight ρ := by
  ext i j
  simp only [conjTranspose_apply, WildeQIT.partialTraceRight, of_apply, star_sum]
  apply Finset.sum_congr rfl; intro k _
  have := congrFun (congrFun hρ (i, k)) (j, k)
  simpa [conjTranspose_apply] using this

theorem herm_partialTraceL {ιA ιB : Type} [Fintype ιA] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hρ : ρᴴ = ρ) : (WildeQIT.partialTraceLeft ρ)ᴴ = WildeQIT.partialTraceLeft ρ := by
  ext i j
  simp only [conjTranspose_apply, WildeQIT.partialTraceLeft, of_apply, star_sum]
  apply Finset.sum_congr rfl; intro k _
  have := congrFun (congrFun hρ (k, i)) (k, j)
  simpa [conjTranspose_apply] using this

/-! ### The coordinate hypotheses for a purification -/

theorem mkCoordHyp (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω) (sA : Matrix S.Alice S.Alice ℂ) (sB : Matrix S.Bob S.Bob ℂ)
    (hsA : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (hsB : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    {kA lA kB lB : ℕ} (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) S.Alice ℂ)
    (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) S.Bob ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (hCA1 : CA * CAᴴ = 1) (hCA2 : CAᴴ * CA = sA) (hCB1 : CB * CBᴴ = 1) (hCB2 : CBᴴ * CB = sB)
    (hQ : ∀ i, CB * (sB * (S.bobMeasurement 0).effect i * sB) * CBᴴ = coordProj i)
    (hΩ' : ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω = c3vec η ϕ)
    (hA : ∀ x a, (x.val ≤ 1 ∨ a.val ≤ 1) →
      CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ = blockOf (Astar x a)) :
    CoordHyp (fun x a => CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ)
      (fun y b => CB * (sB * (S.bobMeasurement y).effect b * sB) * CBᴴ) η ϕ := by
  have hsA2 : sA * sA = sA := hsA.2.1
  have hsB2 : sB * sB = sB := hsB.2.1
  have hsAH : sAᴴ = sA := hsA.1
  have hsBH : sBᴴ = sB := hsB.1
  have hCAs : CA * sA = CA := by rw [← hCA2, ← Matrix.mul_assoc, hCA1, Matrix.one_mul]
  have hCBs : CB * sB = CB := by rw [← hCB2, ← Matrix.mul_assoc, hCB1, Matrix.one_mul]
  have hΩA := W59C2.aliceOp_supp Ω sA hsA
  have hΩB := W59C2.bobOp_supp Ω sB hsB
  set At : Fin 4 → Fin 5 → Matrix (W59C2.XS kA lA) (W59C2.XS kA lA) ℂ :=
    fun x a => CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ with hAt
  set Bt : Fin 3 → Fin 5 → Matrix (W59C2.XS kB lB) (W59C2.XS kB lB) ℂ :=
    fun y b => CB * (sB * (S.bobMeasurement y).effect b * sB) * CBᴴ with hBt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y a b hl
    have e1 : (jointOp (sA * (S.aliceMeasurement x).effect a * sA)
        (sB * (S.bobMeasurement y).effect b * sB) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) =
        jointOp sA sB * jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) *
          jointOp sA sB := by
      rw [W59C2.jointOp_mul, W59C2.jointOp_mul]
    have e2 : (jointOp sA sB : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = Ω := by
      rw [← W59C2.aliceOp_bobOp, ← mulVec_mulVec, hΩB, hΩA]
    have hJ : (jointOp (sA * (S.aliceMeasurement x).effect a * sA)
        (sB * (S.bobMeasurement y).effect b * sB) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
      rw [e1, ← mulVec_mulVec, e2, ← mulVec_mulVec, W59C2.perfect_zero S hS Ω hΩ x y a b hl,
        mulVec_zero]
    rw [← hΩ', hAt, hBt]
    simp only []
    rw [W59C2.restrict_zero CA CB _ _ (by rw [hCA2, Matrix.mul_assoc, hsA2])
      (by rw [hCB2, Matrix.mul_assoc, hsB2]), hJ, mulVec_zero]
  · intro X hX
    rw [← hΩ'] at hX
    have h1 := congrArg (fun v => ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) hX
    simp only [mulVec_zero] at h1
    rw [mulVec_mulVec, mulVec_mulVec, W59C2.conj_kron CA CB X sB hCB2, ← mulVec_mulVec, hΩB] at h1
    have h2 := W59C2.faithful_A Ω sA hsA _ h1
    rw [Matrix.mul_assoc, hCAs] at h2
    calc X = (CA * CAᴴ) * X * (CA * CAᴴ) := by rw [hCA1, Matrix.one_mul, Matrix.mul_one]
      _ = CA * (CAᴴ * X * CA) * CAᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  · intro Y hY
    rw [← hΩ'] at hY
    have h1 := congrArg (fun v => ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) hY
    simp only [mulVec_zero] at h1
    rw [mulVec_mulVec, mulVec_mulVec, W59C2.conj_kronB CA CB Y sA hCA2, ← mulVec_mulVec, hΩA] at h1
    have h2 := W59C2.faithful_B Ω sB hsB _ h1
    rw [Matrix.mul_assoc, hCBs] at h2
    calc Y = (CB * CBᴴ) * Y * (CB * CBᴴ) := by rw [hCB1, Matrix.one_mul, Matrix.mul_one]
      _ = CB * (CBᴴ * Y * CB) * CBᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  · intro x
    simp only [hAt]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      (S.aliceMeasurement x).complete, Matrix.mul_one, hsA2, hCAs, hCA1]
  · intro y
    simp only [hBt]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      (S.bobMeasurement y).complete, Matrix.mul_one, hsB2, hCBs, hCB1]
  · intro x a
    simp only [hAt]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hsAH, ((S.aliceMeasurement x).positive a).1]
    simp only [Matrix.mul_assoc]
  · intro y b
    simp only [hBt]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hsBH, ((S.bobMeasurement y).positive b).1]
    simp only [Matrix.mul_assoc]
  · intro x a h; exact hA x a h
  · intro i; exact hQ i


theorem ideal_psi_norm : star psiStar ⬝ᵥ psiStar = 1 := by
  rw [star_psiStar]
  simp only [dotProduct, Fintype.sum_prod_type, psiStar_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_eq']
  rw [Fin.sum_univ_five]
  have h17 : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 17 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 17 := by positivity
    exact_mod_cast this.ne'
  simp only [show dval 0 = 2 from rfl, show dval 1 = 2 from rfl, show dval 2 = 2 from rfl,
    show dval 3 = 2 from rfl, show dval 4 = 1 from rfl]
  push_cast
  field_simp
  rw [h17]; norm_num

/-! ### Final assembly lemmas -/

theorem Astar_idem (x : Fin 4) (a : Fin 5) : Astar x a * Astar x a = Astar x a := by
  have h : ∀ x a, AIm x a * AIm x a = 2 • AIm x a := by decide
  have hc : ∀ i j, (∑ k, (AIm x a i k : ℂ) * AIm x a k j) = 2 * AIm x a i j := by
    intro i j
    have := congrFun (congrFun (h x a) i) j
    simp only [mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  rw [Astar_int]
  ext i j
  simp only [Matrix.smul_apply, mul_apply, map_apply, smul_eq_mul]
  rw [show ∑ k, 1 / 2 * (AIm x a i k : ℂ) * (1 / 2 * AIm x a k j) =
      1 / 4 * ∑ k, (AIm x a i k : ℂ) * AIm x a k j by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, hc]
  ring

theorem Bstar_idem (y : Fin 3) (b : Fin 5) : Bstar y b * Bstar y b = Bstar y b := by
  have h : ∀ y b, BIm y b * BIm y b = 8 • BIm y b := by decide
  have hc : ∀ i j, (∑ k, (BIm y b i k : ℂ) * BIm y b k j) = 8 * BIm y b i j := by
    intro i j
    have := congrFun (congrFun (h y b) i) j
    simp only [mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  rw [Bstar_int]
  ext i j
  simp only [Matrix.smul_apply, mul_apply, map_apply, smul_eq_mul]
  rw [show ∑ k, 1 / 8 * (BIm y b i k : ℂ) * (1 / 8 * BIm y b k j) =
      1 / 64 * ∑ k, (BIm y b i k : ℂ) * BIm y b k j by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, hc]
  ring

open scoped ComplexOrder in
theorem povm_compl {ι : Type} [Fintype ι] [DecidableEq ι] (E : Fin 5 → Matrix ι ι ℂ)
    (hE : ∀ t, (E t).PosSemidef) (hsum : ∑ t, E t = 1) (a : Fin 5) : (1 - E a).PosSemidef := by
  have : 1 - E a = ∑ t ∈ Finset.univ.erase a, E t := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; abel
  rw [this]
  exact Matrix.posSemidef_sum _ (fun t _ => hE t)

theorem compressed_idem {ι : Type} [Fintype ι] [DecidableEq ι] {k l : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (hJ : Jᴴ * J = 1)
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ) (s M : Matrix ι ι ℂ) (hC : Cᴴ * C = s)
    (hCC : C * Cᴴ = 1) (hss : s * s = s) (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : X * X = X)
    (hint : J * (C * (s * M * s) * Cᴴ) = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J) :
    (s * M * s) * (s * M * s) = s * M * s := by
  set At := C * (s * M * s) * Cᴴ with hAt
  have hAt' : At = Jᴴ * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J := by
    rw [Matrix.mul_assoc, ← hint, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hAA : At * At = At := by
    calc At * At = Jᴴ * ((X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (J * At)) := by
          rw [hAt']; simp only [Matrix.mul_assoc]
      _ = Jᴴ * ((X * X) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J := by
          rw [hint, ← Matrix.mul_assoc (X ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = At := by rw [hX, hAt']
  have hsMs : Cᴴ * At * C = s * M * s := by
    rw [hAt]
    calc Cᴴ * (C * (s * M * s) * Cᴴ) * C = (Cᴴ * C) * (s * M * s) * (Cᴴ * C) := by
          simp only [Matrix.mul_assoc]
      _ = s * M * s := by
          rw [hC]; simp only [Matrix.mul_assoc]; rw [hss, ← Matrix.mul_assoc s s, hss]
  rw [← hsMs]
  calc Cᴴ * At * C * (Cᴴ * At * C) = Cᴴ * At * (C * Cᴴ) * At * C := by simp only [Matrix.mul_assoc]
    _ = Cᴴ * At * C := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc Cᴴ At At, hAA]

theorem vnorm_of_dot {n : Type} [Fintype n] (χ : n → ℂ) (h : star χ ⬝ᵥ χ = 1) : vnorm χ = 1 := by
  unfold vnorm
  have : ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; simp only [dotProduct, Pi.star_apply]; push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  have h1 : (∑ i, ‖χ i‖ ^ 2 : ℝ) = 1 := by exact_mod_cast this
  rw [h1, Real.sqrt_one]

theorem W_s {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ)
    (s : Matrix ι ι ℂ) (e : ι ≃ Fin n) (hCs : C * s = C) (hss : s * s = s) :
    Wmat J C s e * s = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C := by
  unfold Wmat
  rw [Matrix.add_mul, Matrix.mul_assoc _ C s, hCs, Matrix.mul_assoc (E2mat k n e), Matrix.sub_mul,
    Matrix.one_mul, hss, sub_self, Matrix.mul_zero, add_zero]

theorem W_eff {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ)
    (s M : Matrix ι ι ℂ) (e : ι ≃ Fin n) (hCs : C * s = C) (hss : s * s = s) (hC : Cᴴ * C = s)
    (h14 : (1 - s) * M * s = 0) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hint : J * (C * (s * M * s) * Cᴴ) = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J) :
    Wmat J C s e * M * s = (X ⊗ₖ (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℂ)) * (Wmat J C s e * s) := by
  rw [W_s J C s e hCs hss]
  have h1 : Wmat J C s e * M * s = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * (C * M * s) := by
    unfold Wmat
    rw [Matrix.add_mul, Matrix.add_mul]
    have : E2mat k n e * (1 - s) * M * s = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - s), h14, Matrix.mul_zero]
    rw [this, add_zero]; simp only [Matrix.mul_assoc]
  have h2 : C * M * s = C * (s * M * s) * Cᴴ * C := by
    calc C * M * s = (C * s) * M * (s * s) := by rw [hCs, hss]
      _ = C * (s * M * s) * s := by simp only [Matrix.mul_assoc]
      _ = C * (s * M * s) * Cᴴ * C := by rw [Matrix.mul_assoc _ Cᴴ C, hC]
  rw [h1, h2]
  calc ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * (C * (s * M * s) * Cᴴ * C)
      = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * (J * (C * (s * M * s) * Cᴴ)) * C := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J * C := by
        rw [hint]; simp only [Matrix.mul_assoc]
    _ = (X ⊗ₖ (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℂ)) * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C) := by
        rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [show X ⊗ₖ iota k n = (X * 1) ⊗ₖ ((1 : Matrix (Fin (k + n)) (Fin (k + n)) ℂ) * iota k n) by
          rw [Matrix.mul_one, Matrix.one_mul], mul_kronecker_mul]
        simp only [Matrix.mul_assoc]

theorem kron3_mul {A A' A'' B B' B'' ιE : Type} [Fintype A'] [Fintype A''] [Fintype B'] [Fintype B'']
    [Fintype ιE] [DecidableEq ιE]
    (P : Matrix A A' ℂ) (Q : Matrix B B' ℂ) (P' : Matrix A' A'' ℂ) (Q' : Matrix B' B'' ℂ) :
    ((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * ((P' ⊗ₖ Q') ⊗ₖ (1 : Matrix ιE ιE ℂ)) =
      ((P * P') ⊗ₖ (Q * Q')) ⊗ₖ (1 : Matrix ιE ιE ℂ) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]

end W59G



namespace W59E

open SelfTestG5 W59C2 W59G

section Mk

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

open scoped ComplexOrder in
theorem ptr_psd (Ω : (ιA × ιB) × ιE → ℂ) :
    (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))).PosSemidef := by
  have : WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) =
      (Matrix.of fun p e => Ω (p, e)) * (Matrix.of fun p e => Ω (p, e))ᴴ := by
    ext p q; simp [WildeQIT.partialTraceRight, mul_apply, vecMulVec_apply, conjTranspose_apply]
  rw [this]; exact posSemidef_self_mul_conjTranspose _

theorem ptr_trace (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1) :
    Matrix.trace (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 1 := by
  have := trace_partial Ω (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)
  rw [Matrix.mul_one, one_kronecker_one, one_mulVec] at this
  rw [this]; exact star_dot_self_of_vnorm Ω hΩ

open scoped ComplexOrder in
theorem pvm_psd {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (hH : P.IsHermitian)
    (hP : P * P = P) : P.PosSemidef := by
  have : P = Pᴴ * P := by rw [hH.eq, hP]
  rw [this]; exact posSemidef_conjTranspose_mul_self P

/-- The strategy defined by projective measurements and a unit vector. -/
noncomputable abbrev mkS (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1) :
    SelfTestG5.QPR.Strategy G5 where
  Alice := ιA
  Bob := ιB
  state := ⟨WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)), ptr_psd Ω, ptr_trace Ω hΩ⟩
  aliceMeasurement x := ⟨A x, fun a => pvm_psd _ (hA.1 x a).1 (hA.1 x a).2, hA.2 x⟩
  bobMeasurement y := ⟨B y, fun b => pvm_psd _ (hB.1 y b).1 (hB.1 y b).2, hB.2 y⟩

theorem proj_dot (P : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) (hH : Pᴴ = P) (hP : P * P = P)
    (v : (ιA × ιB) × ιE → ℂ) : star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH, hP]

theorem dot_self_re (v : (ιA × ιB) × ιE → ℂ) : (star v ⬝ᵥ v).re = vnorm v ^ 2 := by
  unfold vnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

theorem jointOp_herm (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    (jointOp (A x a) (B y b) : Matrix ((ιA × ιB) × ιE) _ ℂ)ᴴ = jointOp (A x a) (B y b) ∧
    (jointOp (A x a) (B y b) : Matrix ((ιA × ιB) × ιE) _ ℂ) * jointOp (A x a) (B y b) =
      jointOp (A x a) (B y b) := by
  constructor
  · unfold jointOp; rw [conjTranspose_kronecker, conjTranspose_kronecker, (hA.1 x a).1.eq, (hB.1 y b).1.eq,
      conjTranspose_one]
  · rw [← jointOp_mul, (hA.1 x a).2, (hB.1 y b).2]

theorem mkS_win (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (hperf : lossSum A B Ω = 0) : (mkS A B hA hB Ω hΩ).winProbability = 1 := by
  classical
  set S := mkS A B hA hB Ω hΩ
  have hp : ∀ x y a b, S.outcomeProbability x y a b =
      vnorm ((jointOp (A x a) (B y b) : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ^ 2 := by
    intro x y a b
    show (Matrix.trace (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) * (A x a ⊗ₖ B y b))).re = _
    rw [trace_partial]
    obtain ⟨h1, h2⟩ := jointOp_herm (ιE := ιE) A B hA hB x y a b
    have := proj_dot _ h1 h2 Ω
    unfold jointOp at this
    rw [this, dot_self_re]; rfl
  have hz : ∀ x y a b, ¬ win x y a b → S.outcomeProbability x y a b = 0 := by
    intro x y a b hl
    rw [hp]
    have hnn : ∀ x y a b, 0 ≤ (if win x y a b then 0 else
        vnorm ((jointOp (A x a) (B y b) : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ^ 2) := by
      intro x y a b; split_ifs; exacts [le_rfl, sq_nonneg _]
    unfold lossSum at hperf
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hnn x y a b))))).mp hperf x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Finset.sum_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => hnn x y a b)))).mp h1 y (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => hnn x y a b))).mp h2 a (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn x y a b)).mp h3 b (Finset.mem_univ _)
    simpa [hl] using h4
  unfold SelfTestG5.QPR.Strategy.winProbability
  have hrow : ∀ x y, (∑ a, ∑ b, if G5.predicate x y a b = true then S.outcomeProbability x y a b else 0) = 1 := by
    intro x y
    rw [← S.outcomeProbability_normalized x y]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs with h
    · rfl
    · rw [hz x y a b (fun hw => h ((pred_iff_win' x y a b).mpr hw))]
  simp only [hrow, mul_one]
  simp [G5, Finset.sum_const, Finset.card_univ]
  norm_num

end Mk

/-! ## The coordinate representation `Ψ` -/

theorem Jmap_coiso {k l : ℕ} (c : ℂ) (hc : c * star c = 1) (U : Matrix (Fin k) (Fin l) ℂ)
    (hU : U * Uᴴ = 1) : Jmap k l c U * (Jmap k l c U)ᴴ = 1 := by
  have hU' : ∀ a b : Fin k, ∑ l', U a l' * star (U b l') = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hU a) b
    simpa [mul_apply, conjTranspose_apply, one_apply] using this
  ext ⟨i5, m⟩ ⟨j5, m'⟩
  rw [mul_apply]
  simp only [conjTranspose_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, one_apply, Prod.ext_iff]
  induction i5 using Fin.lastCases with
  | last =>
    induction j5 using Fin.lastCases with
    | last =>
      simp only [Jmap_inl, Jmap_inr, ne_cs1, false_and, if_false, zero_mul, Finset.sum_const_zero,
        zero_add, if_true, star_mul', true_and]
      rw [← hU' m m']
      apply Finset.sum_congr rfl; intro x _
      linear_combination (U m x * star (U m' x)) * hc
    | cast j =>
      simp [Jmap_inl, Jmap_inr, ne_cs1, ne_cs2]
  | cast i =>
    induction j5 using Fin.lastCases with
    | last => simp [Jmap_inl, Jmap_inr, ne_cs1, ne_cs2]
    | cast j =>
      simp only [Jmap_inl, Jmap_inr, ne_cs2, if_false, mul_zero, Finset.sum_const_zero, add_zero,
        Fin.castSucc_inj, star_ite01, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel]
      by_cases h1 : i = j <;> by_cases h2 : m = m' <;> simp [h1, h2, eq_comm]

section PsiRep

variable {n : Type} [Fintype n] [DecidableEq n] {k l : ℕ}

/-- `Ψ(X) = C† J† (X ⊗ I) J C`. -/
def Psi (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (X : Matrix (Fin 5) (Fin 5) ℂ) : Matrix n n ℂ :=
  Cᴴ * Jᴴ * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J * C

theorem Psi_mul (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (hC : C * Cᴴ = 1) (hJ : J * Jᴴ = 1) (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    Psi C J X * Psi C J Y = Psi C J (X * Y) := by
  unfold Psi
  calc Cᴴ * Jᴴ * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J * C * (Cᴴ * Jᴴ * (Y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J * C)
      = Cᴴ * Jᴴ * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (J * (C * Cᴴ) * Jᴴ) *
          (Y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J * C := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hC, Matrix.mul_one, hJ, Matrix.mul_one, Matrix.mul_assoc (Cᴴ * Jᴴ) _ _, ← mul_kronecker_mul,
          Matrix.mul_one]

theorem Psi_add (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (X Y : Matrix (Fin 5) (Fin 5) ℂ) : Psi C J (X + Y) = Psi C J X + Psi C J Y := by
  unfold Psi; rw [add_kronecker]; simp only [Matrix.mul_add, Matrix.add_mul]

theorem Psi_smul (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (c : ℂ) (X : Matrix (Fin 5) (Fin 5) ℂ) : Psi C J (c • X) = c • Psi C J X := by
  unfold Psi; rw [smul_kronecker]; simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem Psi_one (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (hJ : Jᴴ * J = 1) : Psi C J 1 = Cᴴ * C := by
  unfold Psi; rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_assoc (Cᴴ) (Jᴴ) J, hJ, Matrix.mul_one]

/-- `X` is represented by `X⋆`: `X Ψ(Y) = Ψ(X⋆ Y)` for all `Y`. -/
def Rep (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (X : Matrix n n ℂ) (Xs : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ Y, X * Psi C J Y = Psi C J (Xs * Y)

variable {C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ} {J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ}

theorem Rep.mul {X X' : Matrix n n ℂ} {Xs Xs' : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) (h' : Rep C J X' Xs') :
    Rep C J (X * X') (Xs * Xs') := by
  intro Y; rw [Matrix.mul_assoc, h' Y, h, Matrix.mul_assoc]

theorem Rep.add {X X' : Matrix n n ℂ} {Xs Xs' : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) (h' : Rep C J X' Xs') :
    Rep C J (X + X') (Xs + Xs') := by
  intro Y; rw [Matrix.add_mul, h Y, h' Y, Matrix.add_mul, Psi_add]

theorem Rep.sub {X X' : Matrix n n ℂ} {Xs Xs' : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) (h' : Rep C J X' Xs') :
    Rep C J (X - X') (Xs - Xs') := by
  intro Y; rw [Matrix.sub_mul, h Y, h' Y, Matrix.sub_mul, sub_eq_add_neg, sub_eq_add_neg, Psi_add,
    ← neg_one_smul ℂ (Xs' * Y), Psi_smul, neg_one_smul]

theorem Rep.smul (c : ℂ) {X : Matrix n n ℂ} {Xs : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) :
    Rep C J (c • X) (c • Xs) := by
  intro Y; rw [Matrix.smul_mul, h Y, Matrix.smul_mul, Psi_smul]

theorem Rep.neg {X : Matrix n n ℂ} {Xs : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) : Rep C J (-X) (-Xs) := by
  have := h.smul (-1); simpa using this

theorem Rep.one : Rep C J (1 : Matrix n n ℂ) (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  intro Y; rw [Matrix.one_mul, Matrix.one_mul]

theorem Rep.natCast_two {X : Matrix n n ℂ} {Xs : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) :
    Rep C J (2 * X) (2 * Xs) := by
  have e1 : (2 : Matrix n n ℂ) * X = (2 : ℂ) • X := by rw [two_mul, two_smul]
  have e2 : (2 : Matrix (Fin 5) (Fin 5) ℂ) * Xs = (2 : ℂ) • Xs := by rw [two_mul, two_smul]
  rw [e1, e2]; exact h.smul 2

theorem rep_apply {X : Matrix n n ℂ} {Xs : Matrix (Fin 5) (Fin 5) ℂ} (h : Rep C J X Xs) (hJ : Jᴴ * J = 1)
    (s : Matrix n n ℂ) (hs : Cᴴ * C = s) : X * s = Psi C J Xs := by
  rw [← hs, ← Psi_one C J hJ, h, Matrix.mul_one]

end PsiRep

section Coords

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem rep_of {n : Type} [Fintype n] [DecidableEq n] {k l : ℕ} (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ)
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (s M : Matrix n n ℂ) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hC1 : C * Cᴴ = 1) (hC2 : Cᴴ * C = s) (hJ1 : J * Jᴴ = 1) (hJ2 : Jᴴ * J = 1)
    (hMs : M * s = s * M * s) (hi : J * (C * (s * M * s) * Cᴴ) = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J) :
    Rep C J M X := by
  have hss : s * s = s := by rw [← hC2, Matrix.mul_assoc, ← Matrix.mul_assoc C, hC1, Matrix.one_mul]
  have hAt : C * (s * M * s) * Cᴴ = Jᴴ * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J := by
    have := congrArg (Jᴴ * ·) hi
    try simp only at this
    rw [← Matrix.mul_assoc, hJ2, Matrix.one_mul] at this
    rw [this, Matrix.mul_assoc]
  have hPsi : s * M * s = Psi C J X := by
    unfold Psi
    have : s * M * s = Cᴴ * (C * (s * M * s) * Cᴴ) * C := by
      rw [show Cᴴ * (C * (s * M * s) * Cᴴ) * C = (Cᴴ * C) * (s * M * s) * (Cᴴ * C) by
        simp only [Matrix.mul_assoc], hC2]
      calc s * M * s = (s * s) * M * (s * s) := by rw [hss]
        _ = s * (s * M * s) * s := by simp only [Matrix.mul_assoc]
    rw [this, hAt]; simp only [Matrix.mul_assoc]
  have hsPsi : ∀ Y, s * Psi C J Y = Psi C J Y := by
    intro Y; unfold Psi
    rw [← hC2]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc C Cᴴ, hC1, Matrix.one_mul]
  intro Y
  rw [← hsPsi Y, ← Matrix.mul_assoc, hMs, hPsi, Psi_mul C J hC1 hJ1]

theorem coordsD (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (hperf : lossSum A B Ω = 0) (sA : Matrix ιA ιA ℂ) (sB : Matrix ιB ιB ℂ)
    (hsA : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)))))
    (hsB : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω))))) :
    ∃ (kA lA kB lB : ℕ) (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) ιA ℂ)
      (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) ιB ℂ) (UA : Matrix (Fin kA) (Fin lA) ℂ)
      (UB : Matrix (Fin kB) (Fin lB) ℂ) (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ),
      CA * CAᴴ = 1 ∧ CAᴴ * CA = sA ∧ CB * CBᴴ = 1 ∧ CBᴴ * CB = sB ∧
      UA * UAᴴ = 1 ∧ UAᴴ * UA = 1 ∧ UB * UBᴴ = 1 ∧ UBᴴ * UB = 1 ∧
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω = c3vec η ϕ ∧
      ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η ∧
      (∀ x a, Rep CA (Jmap kA lA 1 UA) (A x a) (Astar x a)) ∧
      (∀ y b, Rep CB (Jmap kB lB (-1) UB) (B y b) (Bstar y b)) := by
  set S := mkS A B hA hB Ω hΩ with hSdef
  have hS : S.winProbability = 1 := mkS_win A B hA hB Ω hΩ hperf
  have hΩS : IsPurification S.state.matrix Ω := rfl
  obtain ⟨kA, lA, kB, lB, CA, CB, η, ϕ, hC1⟩ := lemma_C_1 S hS Ω hΩS sA sB hsA hsB
  obtain ⟨UA, UB, hUA1, hUA2, hUB1, hUB2, hamp, hdA2, hdA3, hdB1, hdB2⟩ :=
    lemma_C_2 S hS Ω hΩS sA sB hsA hsB kA lA kB lB CA CB η ϕ hC1
  obtain ⟨hCA1, hCA2, hCB1, hCB2, -, hQ, hc3, hAk⟩ := hC1
  have H := mkCoordHyp S hS Ω hΩS sA sB hsA hsB CA CB η ϕ hCA1 hCA2 hCB1 hCB2 hQ hc3 hAk
  have hdA2' : CA * (sA * (S.aliceMeasurement 2).effect 3 * sA) * CAᴴ -
      CA * (sA * (S.aliceMeasurement 2).effect 2 * sA) * CAᴴ = Dsw (e4 0) UA := by
    rw [← Dsw_eq, ← hdA2]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hdA3' : CA * (sA * (S.aliceMeasurement 3).effect 3 * sA) * CAᴴ -
      CA * (sA * (S.aliceMeasurement 3).effect 2 * sA) * CAᴴ = Dsw (e4 2) UA := by
    rw [← Dsw_eq, ← hdA3]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hdB1' : CB * (sB * (S.bobMeasurement 1).effect 3 * sB) * CBᴴ -
      CB * (sB * (S.bobMeasurement 1).effect 2 * sB) * CBᴴ = Dsw hv UB := by
    rw [← Dsw_eq, ← hdB1]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hdB2' : CB * (sB * (S.bobMeasurement 2).effect 3 * sB) * CBᴴ -
      CB * (sB * (S.bobMeasurement 2).effect 2 * sB) * CBᴴ = Dsw kv UB := by
    rw [← Dsw_eq, ← hdB2]; simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hAint := alice_int H UA hUA1 hdA2' hdA3'
  have hBint := bob_int H UB hUB1 hdB1' hdB2'
  have hsA2 : sA * sA = sA := hsA.2.1
  have hsB2 : sB * sB = sB := hsB.2.1
  have hJAi : (Jmap kA lA 1 UA)ᴴ * Jmap kA lA 1 UA = 1 := Jmap_isometry 1 (by simp) UA hUA2
  have hJBi : (Jmap kB lB (-1) UB)ᴴ * Jmap kB lB (-1) UB = 1 := Jmap_isometry (-1) (by simp) UB hUB2
  have hJAc : Jmap kA lA 1 UA * (Jmap kA lA 1 UA)ᴴ = 1 := Jmap_coiso 1 (by simp) UA hUA1
  have hJBc : Jmap kB lB (-1) UB * (Jmap kB lB (-1) UB)ᴴ = 1 := Jmap_coiso (-1) (by simp) UB hUB1
  refine ⟨kA, lA, kB, lB, CA, CB, UA, UB, η, ϕ, hCA1, hCA2, hCB1, hCB2, hUA1, hUA2, hUB1, hUB2, hc3, hamp,
    ?_, ?_⟩
  · intro x a
    have hi : Jmap kA lA 1 UA * (CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ) =
        (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ)) * Jmap kA lA 1 UA := hAint x a
    have h14 := supp_preserve _ sA ((S.aliceMeasurement x).positive a)
      (povm_compl _ (S.aliceMeasurement x).positive (S.aliceMeasurement x).complete a) hsA.1 hsA2
      (compressed_idem _ hJAi CA sA _ hCA2 hCA1 hsA2 (Astar x a) (Astar_idem x a) hi)
    have hMs : A x a * sA = sA * A x a * sA := by
      have e : (1 - sA) * A x a * sA = 0 := h14
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at e
      exact e
    exact rep_of CA _ sA (A x a) (Astar x a) hCA1 hCA2 hJAc hJAi hMs hi
  · intro y b
    have hi : Jmap kB lB (-1) UB * (CB * (sB * (S.bobMeasurement y).effect b * sB) * CBᴴ) =
        (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) * Jmap kB lB (-1) UB := hBint y b
    have h14 := supp_preserve _ sB ((S.bobMeasurement y).positive b)
      (povm_compl _ (S.bobMeasurement y).positive (S.bobMeasurement y).complete b) hsB.1 hsB2
      (compressed_idem _ hJBi CB sB _ hCB2 hCB1 hsB2 (Bstar y b) (Bstar_idem y b) hi)
    have hMs : B y b * sB = sB * B y b * sB := by
      have e : (1 - sB) * B y b * sB = 0 := h14
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at e
      exact e
    exact rep_of CB _ sB (B y b) (Bstar y b) hCB1 hCB2 hJBc hJBi hMs hi

end Coords

/-! ## Alice's circuit -/

section AliceCircuit

variable {ιA : Type} [Fintype ιA] [DecidableEq ιA] {k l : ℕ}
  {C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ιA ℂ} {J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ}
  {A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ}

theorem rep_TK (hr : ∀ x a, Rep C J (A x a) (Astar x a)) (i : Fin 5) :
    Rep C J (transA A i * labelK A i) (transA Astar i * labelK Astar i) := by
  have rU : Rep C J (opU A) (opU Astar) := (hr 0 0).add (hr 0 1)
  have rW : Rep C J (opW A) (opW Astar) := (hr 0 2).add (hr 0 3)
  have rV : Rep C J (opV A) (opV Astar) := (hr 1 1).add (hr 1 2)
  have rT : Rep C J (opT A) (opT Astar) := (hr 1 3).add (hr 1 4)
  have rf : Rep C J (reflf A) (reflf Astar) := (((hr 0 1).add (hr 0 2)).natCast_two).sub Rep.one
  have rg : Rep C J (reflg A) (reflg Astar) := ((((hr 1 0).add (hr 1 2)).add (hr 1 3)).natCast_two).sub Rep.one
  fin_cases i
  · exact Rep.one.mul (rV.mul rU)
  · exact rf.mul (rT.mul rU)
  · exact rg.mul (rV.mul rW)
  · exact ((rf.mul rg).neg).mul (rT.mul rW)
  · exact (Rep.one.sub ((hr 2 2).natCast_two)).mul (hr 0 4)

theorem rep_L (hr : ∀ x a, Rep C J (A x a) (Astar x a)) (j : Fin 2) :
    Rep C J (labelL A j) (labelL Astar j) := by
  have rU : Rep C J (opU A) (opU Astar) := (hr 0 0).add (hr 0 1)
  have rW : Rep C J (opW A) (opW Astar) := (hr 0 2).add (hr 0 3)
  fin_cases j
  · exact (hr 1 0).mul rU
  · exact (hr 1 0).mul rW

end AliceCircuit

/-- Integer matrices cast to `ℂ`. -/
def cM (X : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℂ := X.map (Int.castRingHom ℂ)

theorem cM_mul (X Y : Matrix (Fin 5) (Fin 5) ℤ) : cM (X * Y) = cM X * cM Y := Matrix.map_mul
theorem cM_add (X Y : Matrix (Fin 5) (Fin 5) ℤ) : cM (X + Y) = cM X + cM Y := by ext i j; simp [cM]
theorem cM_sub (X Y : Matrix (Fin 5) (Fin 5) ℤ) : cM (X - Y) = cM X - cM Y := by ext i j; simp [cM]
theorem cM_one : cM 1 = 1 := by ext i j; simp [cM, one_apply]
theorem cM_neg (X : Matrix (Fin 5) (Fin 5) ℤ) : cM (-X) = -cM X := by ext i j; simp [cM]
theorem cM_smul (n : ℤ) (X : Matrix (Fin 5) (Fin 5) ℤ) : cM (n • X) = (n : ℂ) • cM X := by
  ext i j; simp only [cM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast]
theorem Astar_cM (x : Fin 4) (a : Fin 5) : Astar x a = (1 / 2 : ℂ) • cM (AIm x a) := by
  rw [Astar_int]; rfl
theorem single_cM (i : Fin 5) : Matrix.single 0 i (1 : ℂ) = cM (Matrix.single 0 i 1) := by
  ext a b; simp [cM, Matrix.single_apply]

theorem two_mul_mat (X : Matrix (Fin 5) (Fin 5) ℂ) : (2 : Matrix (Fin 5) (Fin 5) ℂ) * X = (2 : ℂ) • X := by
  rw [two_mul, two_smul]

theorem numTK : ∀ i : Fin 5, transA Astar i * labelK Astar i = Matrix.single 0 i 1 := by
  intro i
  fin_cases i
  · show 1 * (opV Astar * opU Astar) = _
    simp only [opV, opU, Astar_cM, ← smul_add, ← cM_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      ← cM_mul, smul_smul, single_cM]
    have : (AIm 1 1 + AIm 1 2) * (AIm 0 0 + AIm 0 1) = (4 : ℤ) • Matrix.single 0 0 1 := by decide
    rw [this, cM_smul, smul_smul]; norm_num
  · show reflf Astar * (opT Astar * opU Astar) = _
    simp only [reflf, opT, opU, Astar_cM, ← smul_add, ← cM_add, two_mul_mat, smul_smul, Matrix.smul_mul,
      Matrix.mul_smul, ← cM_mul, single_cM]
    norm_num
    rw [← cM_one, ← cM_sub, ← cM_mul]
    have : (AIm 0 1 + AIm 0 2 - 1) * ((AIm 1 3 + AIm 1 4) * (AIm 0 0 + AIm 0 1)) =
      (4 : ℤ) • Matrix.single 0 1 1 := by decide
    rw [this, cM_smul, smul_smul]; norm_num
  · show reflg Astar * (opV Astar * opW Astar) = _
    simp only [reflg, opV, opW, Astar_cM, ← smul_add, ← cM_add, two_mul_mat, smul_smul, Matrix.smul_mul,
      Matrix.mul_smul, ← cM_mul, single_cM]
    norm_num
    rw [← cM_one, ← cM_sub, ← cM_mul]
    have : (AIm 1 0 + AIm 1 2 + AIm 1 3 - 1) * ((AIm 1 1 + AIm 1 2) * (AIm 0 2 + AIm 0 3)) =
      (4 : ℤ) • Matrix.single 0 2 1 := by decide
    rw [this, cM_smul, smul_smul]; norm_num; rfl
  · show -(reflf Astar * reflg Astar) * (opT Astar * opW Astar) = _
    simp only [reflf, reflg, opT, opW, Astar_cM, ← smul_add, ← cM_add, two_mul_mat, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← cM_mul, single_cM]
    norm_num
    rw [← cM_one, ← cM_sub, ← cM_sub, ← cM_mul, ← cM_mul]
    have : (AIm 0 1 + AIm 0 2 - 1) * (AIm 1 0 + AIm 1 2 + AIm 1 3 - 1) * ((AIm 1 3 + AIm 1 4) * (AIm 0 2 + AIm 0 3)) =
      (-4 : ℤ) • Matrix.single 0 3 1 := by decide
    rw [this, cM_smul, smul_smul]; norm_num; rfl
  · show (1 - 2 * Astar 2 2) * Astar 0 4 = _
    simp only [Astar_cM, two_mul_mat, smul_smul, Matrix.smul_mul, Matrix.mul_smul, single_cM]
    norm_num
    rw [← cM_one, ← cM_sub, ← cM_mul]
    have : (1 - AIm 2 2) * AIm 0 4 = (2 : ℤ) • Matrix.single 0 4 1 := by decide
    rw [this, cM_smul, smul_smul]; norm_num; rfl

theorem numL : ∀ j : Fin 2, labelL Astar j = 0 := by
  intro j
  fin_cases j
  · show Astar 1 0 * opU Astar = 0
    simp only [opU, Astar_cM, ← smul_add, ← cM_add, Matrix.smul_mul, Matrix.mul_smul, ← cM_mul, smul_smul]
    have : AIm 1 0 * (AIm 0 0 + AIm 0 1) = 0 := by decide
    rw [this]; ext a b; simp [cM]
  · show Astar 1 0 * opW Astar = 0
    simp only [opW, Astar_cM, ← smul_add, ← cM_add, Matrix.smul_mul, Matrix.mul_smul, ← cM_mul, smul_smul]
    have : AIm 1 0 * (AIm 0 2 + AIm 0 3) = 0 := by decide
    rw [this]; ext a b; simp [cM]

section AliceClaim

variable {ιA : Type} [Fintype ιA] [DecidableEq ιA] {k l : ℕ}
  {C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ιA ℂ} {J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ}
  {A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ}

theorem Psi_zero' : Psi C J 0 = 0 := by unfold Psi; simp

theorem Psi_sum' (f : Fin 5 → Matrix (Fin 5) (Fin 5) ℂ) : Psi C J (∑ j, f j) = ∑ j, Psi C J (f j) := by
  simp only [Fin.sum_univ_five, Psi_add]

theorem single_mul_eq (X : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 5) :
    Matrix.single 0 i 1 * X = ∑ j, X i j • Matrix.single 0 j (1 : ℂ) := by
  ext a b
  simp only [mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a = 0
  · subst ha; simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
  · have : (0 : Fin 5) ≠ a := Ne.symm ha
    simp [this]

theorem VA_entry (M : Matrix ιA ιA ℂ) (i : Fin 5) (c : ιA) (f : Fin 3) (c' : ιA) :
    (VAmat A * M) (i, (c, f)) c' = (coeffA A i f * M) c c' := by
  simp [VAmat, mul_apply]

theorem kronVA_entry (X : Matrix (Fin 5) (Fin 5) ℂ) (N : Matrix (Fin 5 × (ιA × Fin 3)) ιA ℂ)
    (i : Fin 5) (q : ιA × Fin 3) (c' : ιA) :
    ((X ⊗ₖ (1 : Matrix (ιA × Fin 3) (ιA × Fin 3) ℂ)) * N) (i, q) c' = ∑ j, X i j * N (j, q) c' := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem alice_claim (hr : ∀ x a, Rep C J (A x a) (Astar x a)) (hJ : Jᴴ * J = 1)
    (sA : Matrix ιA ιA ℂ) (hCs : Cᴴ * C = sA) (x : Fin 4) (a : Fin 5) :
    VAmat A * A x a * sA = (Astar x a ⊗ₖ (1 : Matrix (ιA × Fin 3) (ιA × Fin 3) ℂ)) * VAmat A * sA := by
  have key : ∀ i f, coeffA A i f * (A x a * sA) = ∑ j, Astar x a i j • (coeffA A j f * sA) := by
    intro i f
    fin_cases f
    · show transA A i * labelK A i * (A x a * sA) = ∑ j, Astar x a i j • (transA A j * labelK A j * sA)
      rw [← Matrix.mul_assoc, rep_apply ((rep_TK hr i).mul (hr x a)) hJ sA hCs, numTK, single_mul_eq, Psi_sum']
      apply Finset.sum_congr rfl; intro j _
      rw [Psi_smul, rep_apply (rep_TK hr j) hJ sA hCs, numTK]
    · show (if i = 0 then labelL A 0 else 0) * (A x a * sA) =
        ∑ j, Astar x a i j • ((if j = 0 then labelL A 0 else 0) * sA)
      have h1 : labelL A 0 * (A x a * sA) = 0 := by
        rw [← Matrix.mul_assoc, rep_apply ((rep_L hr 0).mul (hr x a)) hJ sA hCs, numL, Matrix.zero_mul, Psi_zero']
      have h2 : labelL A 0 * sA = 0 := by rw [rep_apply (rep_L hr 0) hJ sA hCs, numL, Psi_zero']
      split_ifs <;> simp [h1, h2, ite_mul, Matrix.zero_mul]
    · show (if i = 0 then labelL A 1 else 0) * (A x a * sA) =
        ∑ j, Astar x a i j • ((if j = 0 then labelL A 1 else 0) * sA)
      have h1 : labelL A 1 * (A x a * sA) = 0 := by
        rw [← Matrix.mul_assoc, rep_apply ((rep_L hr 1).mul (hr x a)) hJ sA hCs, numL, Matrix.zero_mul, Psi_zero']
      have h2 : labelL A 1 * sA = 0 := by rw [rep_apply (rep_L hr 1) hJ sA hCs, numL, Psi_zero']
      split_ifs <;> simp [h1, h2, ite_mul, Matrix.zero_mul]
  ext ⟨i, ⟨c, f⟩⟩ c'
  rw [Matrix.mul_assoc, VA_entry, key, Matrix.mul_assoc, kronVA_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, VA_entry]

end AliceClaim

/-! ## Bob's circuit numerics -/

def Fs : Matrix (Fin 5) (Fin 5) ℂ := !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, -1, 0, 0; 0, 0, 0, 0, -1]
def Gs : Matrix (Fin 5) (Fin 5) ℂ := !![0, 0, 1, 0, 0; 0, 0, 0, -1, 0; 1, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, 0, 0, 1]
def Ds : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-1, 0, 0, 0, 0; 0, -Complex.I, 0, 0, 0; 0, 0, Complex.I, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 1]
noncomputable def Rs : Matrix (Fin 5) (Fin 5) ℂ := !![3/4, 1/4, -1/4, -1/4, 1/2; 1/4, 3/4, 1/4, 1/4, -1/2;
  -1/4, 1/4, 3/4, -1/4, 1/2; -1/4, 1/4, -1/4, 3/4, 1/2; 1/2, -1/2, 1/2, 1/2, 0]
def Ps : Matrix (Fin 5) (Fin 5) ℂ := !![-1, -Complex.I, -Complex.I, -1, 0; 1, -Complex.I, Complex.I, -1, 0;
  -1, -Complex.I, Complex.I, 1, 0; -1, Complex.I, Complex.I, -1, 0; 0, 0, 0, 0, 2]

theorem Fs_eq : reflF Bstar = Fs := by
  ext a b
  simp only [reflF, Bstar_int, two_mul_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    map_apply, smul_eq_mul, one_apply]
  fin_cases a <;> fin_cases b <;> simp [BIm, bZ, mBZ, Fs] <;> norm_num

theorem Gs_eq : reflG Bstar = Gs := by
  ext a b
  simp only [reflG, Bstar_int, two_mul_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    map_apply, smul_eq_mul, one_apply]
  fin_cases a <;> fin_cases b <;> simp [BIm, bZ, mBZ, Gs] <;> norm_num

theorem Rs_eq : (1 : Matrix (Fin 5) (Fin 5) ℂ) - 2 * Bstar 1 2 = Rs := by
  ext a b
  simp only [Bstar_int, two_mul_mat, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul, one_apply]
  fin_cases a <;> fin_cases b <;> simp [BIm, bZ, mBZ, Rs] <;> norm_num

theorem Ds_eq : phaseD Bstar hv = Ds := by
  ext a b
  simp only [phaseD, Bstar_zero, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  fin_cases a <;> fin_cases b <;> simp [hv, Ds] <;> norm_num

theorem Ps_eq : Ds * (1 + Complex.I • Fs) * (1 + Complex.I • Gs) = Ps := by
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    simp [Ds, Fs, Gs, Ps, Matrix.one_apply] <;> ring_nf <;> simp [Complex.ext_iff] <;> norm_num

theorem final4 : Psᴴ * Rs * (Ps * Matrix.single 4 4 1) = (-4 : ℂ) • Matrix.single 0 4 1 := by
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Ps, Rs, Matrix.single_apply] <;> ring_nf <;> simp [Complex.ext_iff] <;> norm_num

/-! ## Stars of the chart -/

def starPh {n : Type} [Fintype n] (X : Fin 3 → Fin 5 → Matrix n n ℂ) (w : Fin 4 → ℝ) : Matrix n n ℂ :=
  ((2 * w 0 : ℝ) : ℂ) • X 0 0 - (star (Complex.I * ((2 * w 1 : ℝ) : ℂ))) • X 0 1
    - (star (Complex.I * ((2 * w 2 : ℝ) : ℂ))) • X 0 2 + ((2 * w 3 : ℝ) : ℂ) • X 0 3 + X 0 4

theorem star_phaseD {n : Type} [Fintype n] [DecidableEq n] (X : Fin 3 → Fin 5 → Matrix n n ℂ)
    (hX : ∀ y b, (X y b)ᴴ = X y b) (w : Fin 4 → ℝ) : star (phaseD X w) = starPh X w := by
  unfold phaseD starPh
  simp only [star_add, star_sub, star_smul, star_eq_conjTranspose, hX, Complex.star_def, Complex.conj_ofReal]

theorem star_halfTurn {n : Type} [Fintype n] [DecidableEq n] (L : Matrix n n ℂ) (hL : Lᴴ = L) :
    star (halfTurn L) = (star ((Real.sqrt 2 : ℂ)⁻¹)) • (1 + (star Complex.I) • L) := by
  unfold halfTurn
  rw [star_smul, star_add, star_one, star_smul, star_eq_conjTranspose L, hL]

theorem refl_herm {n : Type} [Fintype n] [DecidableEq n] (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    (2 * (P + Q) - 1)ᴴ = 2 * (P + Q) - 1 := by
  rw [conjTranspose_sub, conjTranspose_one, show (2 : Matrix n n ℂ) * (P + Q) = (2 : ℂ) • (P + Q) by
    rw [two_mul, two_smul], conjTranspose_smul, conjTranspose_add, hP, hQ]; simp

theorem refl_herm3 {n : Type} [Fintype n] [DecidableEq n] (P Q R : Matrix n n ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hR : Rᴴ = R) : (2 * (P + Q + R) - 1)ᴴ = 2 * (P + Q + R) - 1 := by
  rw [conjTranspose_sub, conjTranspose_one, show (2 : Matrix n n ℂ) * (P + Q + R) = (2 : ℂ) • (P + Q + R) by
    rw [two_mul, two_smul], conjTranspose_smul, conjTranspose_add, conjTranspose_add, hP, hQ, hR]; simp

theorem chart_eq {n : Type} [Fintype n] [DecidableEq n] (X : Fin 3 → Fin 5 → Matrix n n ℂ)
    (hX : ∀ y b, (X y b)ᴴ = X y b) (w : Fin 4 → ℝ) :
    chart X w = (star ((Real.sqrt 2 : ℂ)⁻¹) • (1 + (star Complex.I) • reflG X)) *
      (star ((Real.sqrt 2 : ℂ)⁻¹) • (1 + (star Complex.I) • reflF X)) * starPh X w := by
  have hG : (reflG X)ᴴ = reflG X := by unfold reflG; exact refl_herm3 _ _ _ (hX 1 0) (hX 1 2) (hX 1 3)
  have hF : (reflF X)ᴴ = reflF X := by unfold reflF; exact refl_herm _ _ (hX 1 0) (hX 1 1)
  unfold chart
  rw [star_mul, star_mul, star_phaseD X hX, star_halfTurn _ hG, star_halfTurn _ hF, Matrix.mul_assoc]

theorem star_chart {n : Type} [Fintype n] [DecidableEq n] (X : Fin 3 → Fin 5 → Matrix n n ℂ) (w : Fin 4 → ℝ) :
    star (chart X w) = phaseD X w * halfTurn (reflF X) * halfTurn (reflG X) := by
  unfold chart; rw [star_star]

theorem Bstar_herm (y : Fin 3) (b : Fin 5) : (Bstar y b)ᴴ = Bstar y b := by
  ext i j
  simp only [conjTranspose_apply, Bstar_int, Matrix.smul_apply, map_apply, smul_eq_mul, BIm, of_apply]
  simp [star_mul']
  try ring_nf
  try simp

theorem csq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem numTKB : ∀ j : Fin 5, transB Bstar j * labelQ Bstar j = Matrix.single 0 j 1 := by
  intro j
  fin_cases j
  · show 1 * Bstar 0 0 = _; rw [Matrix.one_mul, Bstar_zero]; rfl
  · show reflF Bstar * Bstar 0 1 = _
    rw [Fs_eq, Bstar_zero]; ext a b; simp only [mul_apply, Fin.sum_univ_five]
    fin_cases a <;> fin_cases b <;> simp [Fs, Matrix.single_apply]
  · show reflG Bstar * Bstar 0 2 = _
    rw [Gs_eq, Bstar_zero]; ext a b; simp only [mul_apply, Fin.sum_univ_five]
    fin_cases a <;> fin_cases b <;> simp [Gs, Matrix.single_apply]
  · show -(reflF Bstar * reflG Bstar) * Bstar 0 3 = _
    rw [Fs_eq, Gs_eq, Bstar_zero]; ext a b; simp only [mul_apply, Fin.sum_univ_five, Matrix.neg_apply]
    fin_cases a <;> fin_cases b <;> simp [Fs, Gs, Matrix.single_apply]
  · show -(chart Bstar hv * (1 - 2 * Bstar 1 2) * star (chart Bstar hv)) * Bstar 0 4 = _
    have hs : star (chart Bstar hv) = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) • Ps := by
      rw [star_chart, Ds_eq, Fs_eq, Gs_eq, ← Ps_eq]
      unfold halfTurn
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    have hc : chart Bstar hv = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) • Psᴴ := by
      rw [← star_star (chart Bstar hv), hs, star_smul, star_eq_conjTranspose]
      congr 1
      simp [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    rw [hs, hc, csq, Rs_eq, Bstar_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have e : Psᴴ * (Rs * (Ps * Matrix.single 4 4 1)) = (-4 : ℂ) • Matrix.single 0 4 1 := by
      rw [← final4]; simp only [Matrix.mul_assoc]
    rw [neg_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, e, smul_smul, ← neg_smul]
    norm_num
    rfl

section BobClaim

variable {ιB : Type} [Fintype ιB] [DecidableEq ιB] {k l : ℕ}
  {C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ιB ℂ} {J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ}
  {B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ}

theorem rep_TKB (hr : ∀ y b, Rep C J (B y b) (Bstar y b)) (hBH : ∀ y b, (B y b)ᴴ = B y b) (j : Fin 5) :
    Rep C J (transB B j * labelQ B j) (transB Bstar j * labelQ Bstar j) := by
  have rF : Rep C J (reflF B) (reflF Bstar) := (((hr 1 0).add (hr 1 1)).natCast_two).sub Rep.one
  have rG : Rep C J (reflG B) (reflG Bstar) := ((((hr 1 0).add (hr 1 2)).add (hr 1 3)).natCast_two).sub Rep.one
  have rPh : Rep C J (phaseD B hv) (phaseD Bstar hv) :=
    (((((hr 0 0).smul _).sub ((hr 0 1).smul _)).sub ((hr 0 2).smul _)).add ((hr 0 3).smul _)).add (hr 0 4)
  have rsPh : Rep C J (starPh B hv) (starPh Bstar hv) :=
    (((((hr 0 0).smul _).sub ((hr 0 1).smul _)).sub ((hr 0 2).smul _)).add ((hr 0 3).smul _)).add (hr 0 4)
  have rE : ∀ {L Ls}, Rep C J L Ls → Rep C J (halfTurn L) (halfTurn Ls) := fun h =>
    (Rep.one.add (h.smul Complex.I)).smul _
  have rsE : ∀ {L Ls}, Rep C J L Ls → Rep C J (star ((Real.sqrt 2 : ℂ)⁻¹) • (1 + (star Complex.I) • L))
      (star ((Real.sqrt 2 : ℂ)⁻¹) • (1 + (star Complex.I) • Ls)) := fun h =>
    (Rep.one.add (h.smul _)).smul _
  have rchart : Rep C J (chart B hv) (chart Bstar hv) := by
    rw [chart_eq B hBH, chart_eq Bstar Bstar_herm]; exact ((rsE rG).mul (rsE rF)).mul rsPh
  have rschart : Rep C J (star (chart B hv)) (star (chart Bstar hv)) := by
    rw [star_chart, star_chart]; exact (rPh.mul (rE rF)).mul (rE rG)
  fin_cases j
  · exact Rep.one.mul (hr 0 0)
  · exact rF.mul (hr 0 1)
  · exact rG.mul (hr 0 2)
  · exact ((rF.mul rG).neg).mul (hr 0 3)
  · exact ((rchart.mul (Rep.one.sub (hr 1 2).natCast_two)).mul rschart).neg.mul (hr 0 4)

theorem VB_entry (M : Matrix ιB ιB ℂ) (j : Fin 5) (c c' : ιB) :
    (VBmat B * M) (j, c) c' = (coeffB B j * M) c c' := by
  simp [VBmat, mul_apply]

theorem kronVB_entry (X : Matrix (Fin 5) (Fin 5) ℂ) (N : Matrix (Fin 5 × ιB) ιB ℂ) (j : Fin 5) (c c' : ιB) :
    ((X ⊗ₖ (1 : Matrix ιB ιB ℂ)) * N) (j, c) c' = ∑ k, X j k * N (k, c) c' := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem bob_claim (hr : ∀ y b, Rep C J (B y b) (Bstar y b)) (hBH : ∀ y b, (B y b)ᴴ = B y b)
    (hJ : Jᴴ * J = 1) (sB : Matrix ιB ιB ℂ) (hCs : Cᴴ * C = sB) (y : Fin 3) (b : Fin 5) :
    VBmat B * B y b * sB = (Bstar y b ⊗ₖ (1 : Matrix ιB ιB ℂ)) * VBmat B * sB := by
  have key : ∀ j, coeffB B j * (B y b * sB) = ∑ k, Bstar y b j k • (coeffB B k * sB) := by
    intro j
    show transB B j * labelQ B j * (B y b * sB) = ∑ k, Bstar y b j k • (transB B k * labelQ B k * sB)
    rw [← Matrix.mul_assoc, rep_apply ((rep_TKB hr hBH j).mul (hr y b)) hJ sB hCs, numTKB, single_mul_eq,
      Psi_sum']
    apply Finset.sum_congr rfl; intro k _
    rw [Psi_smul, rep_apply (rep_TKB hr hBH k) hJ sB hCs, numTKB]
  ext ⟨j, c⟩ c'
  rw [Matrix.mul_assoc, VB_entry, key, Matrix.mul_assoc, kronVB_entry]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, VB_entry]

end BobClaim

/-! ## The state -/

theorem Psi_single_entry {n : Type} [Fintype n] [DecidableEq n] {k l : ℕ}
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ) (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (i : Fin 5) (c d : n) :
    Psi C J (Matrix.single (0 : Fin 5) i (1 : ℂ)) c d = ∑ κ, (Cᴴ * Jᴴ) c (0, κ) * (J * C) (i, κ) d := by
  have e : Psi C J (Matrix.single (0 : Fin 5) i (1 : ℂ)) =
      ((Cᴴ * Jᴴ : Matrix n (Fin 5 × Fin k) ℂ) *
        (Matrix.single (0 : Fin 5) i (1 : ℂ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) * (J * C) := by
    unfold Psi; simp only [Matrix.mul_assoc]
  rw [e]
  simp only [mul_apply, kroneckerMap_apply, Matrix.single_apply, one_apply, Fintype.sum_prod_type]
  simp only [ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  first
    | done
    | (rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro κ _; rw [Finset.sum_comm];
       simp [Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm])

section StateD

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem VA_s {kA lA : ℕ} {C : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) ιA ℂ}
    {J : Matrix (Fin 5 × Fin kA) ((Fin 4 × Fin kA) ⊕ Fin lA) ℂ} {A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ}
    (hr : ∀ x a, Rep C J (A x a) (Astar x a)) (hJ : Jᴴ * J = 1) (sA : Matrix ιA ιA ℂ) (hCs : Cᴴ * C = sA) :
    VAmat A * sA = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ
      (Matrix.of fun (q : ιA × Fin 3) (κ : Fin kA) => if q.2 = 0 then (Cᴴ * Jᴴ) q.1 (0, κ) else 0)) * (J * C) := by
  ext ⟨i, ⟨c, f⟩⟩ d
  rw [VA_entry]
  conv_rhs => rw [mul_apply]
  simp only [kroneckerMap_apply, one_apply, of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hf : f = 0 ∨ f = 1 ∨ f = 2 := by fin_cases f <;> simp
  rcases hf with rfl | rfl | rfl
  · show (transA A i * labelK A i * sA) c d = _
    rw [rep_apply (rep_TK hr i) hJ sA hCs, numTK, Psi_single_entry]
    simp
  · show ((if i = 0 then labelL A 0 else 0) * sA) c d = _
    have h2 : labelL A 0 * sA = 0 := by rw [rep_apply (rep_L hr 0) hJ sA hCs, numL, Psi_zero']
    split_ifs <;> simp_all
  · show ((if i = 0 then labelL A 1 else 0) * sA) c d = _
    have h2 : labelL A 1 * sA = 0 := by rw [rep_apply (rep_L hr 1) hJ sA hCs, numL, Psi_zero']
    split_ifs <;> simp_all

theorem VB_s {kB lB : ℕ} {C : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) ιB ℂ}
    {J : Matrix (Fin 5 × Fin kB) ((Fin 4 × Fin kB) ⊕ Fin lB) ℂ} {B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ}
    (hr : ∀ y b, Rep C J (B y b) (Bstar y b)) (hBH : ∀ y b, (B y b)ᴴ = B y b) (hJ : Jᴴ * J = 1)
    (sB : Matrix ιB ιB ℂ) (hCs : Cᴴ * C = sB) :
    VBmat B * sB = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ
      (Matrix.of fun (c : ιB) (κ : Fin kB) => (Cᴴ * Jᴴ) c (0, κ))) * (J * C) := by
  ext ⟨j, c⟩ d
  rw [VB_entry]
  conv_rhs => rw [mul_apply]
  simp only [kroneckerMap_apply, one_apply, of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  show (transB B j * labelQ B j * sB) c d = _
  rw [rep_apply (rep_TKB hr hBH j) hJ sB hCs, numTKB, Psi_single_entry]
  rw [eq_comm, Finset.sum_comm]; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

end StateD

end W59E


open SelfTestG5 W59E W59G W59C2

/-- **Lemma D.1** (arXiv:2609.24349v1, p. 28). -/
theorem solution {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (hperf : lossSum A B Ω = 0) (sA : Matrix ιA ιA ℂ) (sB : Matrix ιB ιB ℂ)
    (hsA : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)))))
    (hsB : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω))))) :
    (∀ x a, VAmat A * A x a * sA =
        (Astar x a ⊗ₖ (1 : Matrix (ιA × Fin 3) (ιA × Fin 3) ℂ)) * VAmat A * sA) ∧
    (∀ y b, VBmat B * B y b * sB = (Bstar y b ⊗ₖ (1 : Matrix ιB ιB ℂ)) * VBmat B * sB) ∧
    ∃ χ : ((ιA × Fin 3) × ιB) × ιE → ℂ,
      ((VAmat A ⊗ₖ VBmat B) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω = tensorPsi χ := by
  obtain ⟨kA, lA, kB, lB, CA, CB, UA, UB, η, ϕ, hCA1, hCA2, hCB1, hCB2, hUA1, hUA2, hUB1, hUB2, hc3, hamp,
    hrA, hrB⟩ := coordsD A B hA hB Ω hΩ hperf sA sB hsA hsB
  have hJA : (Jmap kA lA 1 UA)ᴴ * Jmap kA lA 1 UA = 1 := Jmap_isometry 1 (by simp) UA hUA2
  have hJB : (Jmap kB lB (-1) UB)ᴴ * Jmap kB lB (-1) UB = 1 := Jmap_isometry (-1) (by simp) UB hUB2
  have hBH : ∀ y b, (B y b)ᴴ = B y b := fun y b => (hB.1 y b).1
  refine ⟨fun x a => alice_claim hrA hJA sA hCA2 x a, fun y b => bob_claim hrB hBH hJB sB hCB2 y b, ?_⟩
  set Za : Matrix (ιA × Fin 3) (Fin kA) ℂ := Matrix.of fun (q : ιA × Fin 3) (κ : Fin kA) =>
    if q.2 = 0 then (CAᴴ * (Jmap kA lA 1 UA)ᴴ) q.1 (0, κ) else 0 with hZa
  set Zb : Matrix ιB (Fin kB) ℂ := Matrix.of fun (c : ιB) (κ : Fin kB) =>
    (CBᴴ * (Jmap kB lB (-1) UB)ᴴ) c (0, κ) with hZb
  refine ⟨((Za ⊗ₖ Zb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ (((Real.sqrt 17 / 2 : ℝ) : ℂ) • η), ?_⟩
  have hΩs : (jointOp sA sB : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
    rw [← aliceOp_bobOp, ← mulVec_mulVec, W59C2.bobOp_supp Ω sB hsB, W59C2.aliceOp_supp Ω sA hsA]
  have hVA := VA_s hrA hJA sA hCA2
  have hVB := VB_s hrB hBH hJB sB hCB2
  calc ((VAmat A ⊗ₖ VBmat B) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω
      = ((VAmat A ⊗ₖ VBmat B) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ
          ((jointOp sA sB : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) := by rw [hΩs]
    _ = (((VAmat A * sA) ⊗ₖ (VBmat B * sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω := by
        rw [mulVec_mulVec]; unfold jointOp; rw [kron3_mul]
    _ = ((((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ Za) ⊗ₖ ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ Zb)) ⊗ₖ
          (1 : Matrix ιE ιE ℂ)) *ᵥ (((Jmap kA lA 1 UA ⊗ₖ Jmap kB lB (-1) UB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ
            (((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω)) := by
        rw [hVA, hVB, mulVec_mulVec, mulVec_mulVec, kron3_mul, kron3_mul]
        simp only [Matrix.mul_assoc]
        rfl
    _ = tensorPsi (((Za ⊗ₖ Zb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ (((Real.sqrt 17 / 2 : ℝ) : ℂ) • η)) := by
        rw [hc3, JJ_c3vec UA UB η ϕ hamp, kron_iota_tensorGen, tensorPsi_eq]
