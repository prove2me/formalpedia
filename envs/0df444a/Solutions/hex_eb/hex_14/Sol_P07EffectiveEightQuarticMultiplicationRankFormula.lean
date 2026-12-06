-- Prove2me | solution 1 for P07EffectiveEightQuarticMultiplicationRankFormula
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T18:33:55.703101+00:00
-- url     : https://prove2.me/submissions/7d30d8c1-72a0-4aaf-bca3-71bc6fa00d43

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace P07BlockRank
abbrev F2 := ZMod 2
variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

def submoduleProductEquiv {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module F2 V] [Module F2 W] (U : Submodule F2 V) (T : Submodule F2 W) :
    (U.prod T) ≃ₗ[F2] U × T where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_block_diagonal (A : Matrix m n F2) (B : Matrix p q F2) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let bin := (Pi.basisFun F2 n).prod (Pi.basisFun F2 q)
  let bout := (Pi.basisFun F2 m).prod (Pi.basisFun F2 p)
  have hmat : LinearMap.toMatrix bin bout (A.mulVecLin.prodMap B.mulVecLin) =
      Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j) <;> simp [bin, bout, LinearMap.toMatrix_apply]
  rw [← hmat, Matrix.rank_eq_finrank_range_toLin _ bout bin, Matrix.toLin_toMatrix]
  rw [LinearMap.range_prodMap]
  calc
    _ = Module.finrank F2 (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) :=
      (submoduleProductEquiv _ _).finrank_eq
    _ = A.rank + B.rank := by rw [Module.finrank_prod]; rfl

end P07BlockRank

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace P07PairingMultiplication
open P07FourForm P07GlobalUpper

abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

def dual (f : Support → F2) (s : Support) : F2 := f (Finset.univ \ s)

/-- The pairing of the complementary four-form is a submatrix of multiplication. -/
theorem pairing_eq_submatrix (f : Support → F2) :
    pairing (dual f) = (multiplication f).submatrix
      (fun a : Pair => Finset.univ \ a.1) (fun b : Pair => b.1) := by
  classical
  ext a b
  have hdiff : (Finset.univ \ a.1) \ b.1 = Finset.univ \ (a.1 ∪ b.1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
    tauto
  have hsub : b.1 ⊆ Finset.univ \ a.1 ↔ Disjoint a.1 b.1 := by
    rw [Finset.subset_sdiff]
    simp only [Finset.subset_univ, true_and, disjoint_comm]
  by_cases hab : Disjoint a.1 b.1
  · have hcard : (Finset.univ \ (a.1 ∪ b.1)).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_union_of_disjoint hab, a.2, b.2]
    simp [pairing, dual, multiplication, Matrix.submatrix, hab, hsub.mpr hab, hdiff, hcard]
  · have hnot : ¬ b.1 ⊆ Finset.univ \ a.1 := fun hs => hab (hsub.mp hs)
    simp [pairing, multiplication, Matrix.submatrix, hab, hnot]

theorem pairing_rank_le_multiplication_rank (f : Support → F2) :
    (pairing (dual f)).rank ≤ (multiplication f).rank := by
  rw [pairing_eq_submatrix]
  exact Matrix.rank_submatrix_le _ _ _

end P07PairingMultiplication

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradeBlocks
open P07GlobalUpper
abbrev Support := Finset (Fin 8)
abbrev F2 := ZMod 2
abbrev Grade (k : ℕ) := {s : Support // s.card = k}

def block (f : Support → F2) (k : ℕ) : Matrix (Grade (k+4)) (Grade k) F2 :=
  (multiplication f).submatrix Subtype.val Subtype.val

abbrev Rows := Grade 4 ⊕ Grade 5 ⊕ Grade 6 ⊕ Grade 7 ⊕ Grade 8
abbrev Cols := Grade 0 ⊕ Grade 1 ⊕ Grade 2 ⊕ Grade 3 ⊕ Grade 4

def row : Rows → Support := Sum.elim Subtype.val (Sum.elim Subtype.val
  (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)))
def col : Cols → Support := Sum.elim Subtype.val (Sum.elim Subtype.val
  (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)))

def diagonal (f : Support → F2) : Matrix Rows Cols F2 :=
  Matrix.fromBlocks (block f 0) 0 0 (Matrix.fromBlocks (block f 1) 0 0
    (Matrix.fromBlocks (block f 2) 0 0 (Matrix.fromBlocks (block f 3) 0 0 (block f 4))))

private theorem zero_of_card_ne (f : Support → F2) (o i : Support)
    (h : o.card ≠ i.card + 4) : multiplication f o i = 0 := by
  by_contra hn
  have hs : i ⊆ o ∧ (o \ i).card = 4 := by
    by_contra hc
    simp [multiplication, hc] at hn
  have hi : o ∩ i = i := Finset.inter_eq_right.mpr hs.1
  have hc := Finset.card_sdiff_add_card_inter o i
  rw [hi, hs.2] at hc
  omega

theorem submatrix_eq_diagonal (f : Support → F2) :
    (multiplication f).submatrix row col = diagonal f := by
  ext a b
  rcases a with a | a | a | a | a <;>
    rcases b with b | b | b | b | b <;>
    simp only [Matrix.submatrix_apply, row, col, Sum.elim_inl, Sum.elim_inr,
      diagonal, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, block]
  all_goals first | rfl | (apply zero_of_card_ne; simp [Sum.elim, a.2, b.2])

theorem grade_rank_lower_bound (f : Support → F2) :
    (block f 0).rank + (block f 1).rank + (block f 2).rank +
      (block f 3).rank + (block f 4).rank ≤ (multiplication f).rank := by
  classical
  have h := Matrix.rank_submatrix_le (multiplication f) row col
  rw [submatrix_eq_diagonal] at h
  simp only [diagonal, P07BlockRank.rank_block_diagonal] at h
  omega

end P07GradeBlocks

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradePair
open P07GlobalUpper P07FourForm P07GradeBlocks P07PairingMultiplication

noncomputable def complementPair : Pair ≃ Grade 6 where
  toFun a := ⟨Finset.univ \ a.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, a.2]⟩
  invFun a := ⟨Finset.univ \ a.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  right_inv a := by
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)

theorem grade_two_rank_eq_pairing (f : Finset (Fin 8) → ZMod 2) :
    (block f 2).rank = (pairing (dual f)).rank := by
  classical
  have heq : (block f 2).submatrix complementPair (Equiv.refl Pair) = pairing (dual f) := by
    rw [pairing_eq_submatrix]
    rfl
  have h := Matrix.rank_submatrix (block f 2) complementPair (Equiv.refl Pair)
  rw [heq] at h
  exact h.symm

end P07GradePair

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradeContraction
open P07GlobalUpper P07FourForm P07GradeBlocks P07PairingMultiplication

noncomputable def complementCubic (s : Cubic) : Grade 5 :=
  ⟨Finset.univ \ s.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, s.2]⟩
noncomputable def singletonGrade (i : Fin 8) : Grade 1 := ⟨{i}, by simp⟩
noncomputable def complementSingleton (i : Fin 8) : Grade 7 :=
  ⟨Finset.univ \ {i}, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]⟩
noncomputable def cubicGrade (s : Cubic) : Grade 3 := ⟨s.1, s.2⟩

def contractionMatrix (f : Finset (Fin 8) → ZMod 2) : Matrix Cubic (Fin 8) (ZMod 2) :=
  fun s i => if i ∈ s.1 then 0 else dual f (insert i s.1)

private theorem rest_card (s : Cubic) (i : Fin 8) (hi : i ∉ s.1) :
    (Finset.univ \ insert i s.1).card = 4 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_insert_of_notMem hi, s.2]

private theorem grade_entries (f : Finset (Fin 8) → ZMod 2) (s : Cubic) (i : Fin 8) :
    block f 1 (complementCubic s) (singletonGrade i) = contractionMatrix f s i ∧
    block f 3 (complementSingleton i) (cubicGrade s) = contractionMatrix f s i := by
  classical
  have hs1 : ({i} : Finset (Fin 8)) ⊆ Finset.univ \ s.1 ↔ i ∉ s.1 := by simp
  have hs3 : s.1 ⊆ Finset.univ \ ({i} : Finset (Fin 8)) ↔ i ∉ s.1 := by
    rw [Finset.subset_sdiff]
    simp [Finset.disjoint_singleton_right]
  have hd1 : (Finset.univ \ s.1) \ {i} = Finset.univ \ insert i s.1 := by
    ext x; simp <;> tauto
  have hd3 : (Finset.univ \ ({i} : Finset (Fin 8))) \ s.1 = Finset.univ \ insert i s.1 := by
    ext x; simp <;> tauto
  by_cases hi : i ∈ s.1
  · have h1 := (not_congr hs1).mpr (not_not.mpr hi)
    have h3 := (not_congr hs3).mpr (not_not.mpr hi)
    simp [block, multiplication, contractionMatrix, complementCubic, singletonGrade,
      complementSingleton, cubicGrade, hi, h1, h3]
  · have hc := rest_card s i hi
    have h1 := hs1.mpr hi
    have h3 := hs3.mpr hi
    simp [block, multiplication, contractionMatrix, complementCubic, singletonGrade,
      complementSingleton, cubicGrade, hi, h1, h3, hd1, hd3, hc, dual]

theorem matrix_linear (f : Finset (Fin 8) → ZMod 2) :
    (contractionMatrix f).mulVecLin = contractionLinear (dual f) := by
  classical
  ext x s
  simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, contractionMatrix, contractionLinear,
    ite_mul]

theorem grade_one_rank_ge_contraction (f : Finset (Fin 8) → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.range (contractionLinear (dual f))) ≤ (block f 1).rank := by
  classical
  have heq : (block f 1).submatrix complementCubic singletonGrade = contractionMatrix f := by
    ext s i
    exact (grade_entries f s i).1
  have h := Matrix.rank_submatrix_le (block f 1) complementCubic singletonGrade
  rw [heq, Matrix.rank, matrix_linear] at h
  exact h

theorem grade_three_rank_ge_contraction (f : Finset (Fin 8) → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.range (contractionLinear (dual f))) ≤ (block f 3).rank := by
  classical
  letI : Fintype Cubic := by
    unfold Cubic
    infer_instance
  have heq : (block f 3).submatrix complementSingleton cubicGrade =
      Matrix.transpose (contractionMatrix f) := by
    ext i s
    exact (grade_entries f s i).2
  have h := Matrix.rank_submatrix_le (block f 3) complementSingleton cubicGrade
  rw [heq, Matrix.rank_transpose, Matrix.rank, matrix_linear] at h
  exact h

end P07GradeContraction

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradeEnds
open P07GlobalUpper P07FourForm P07GradeBlocks P07PairingMultiplication

theorem nonzero_coefficient_of_effective (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2) (LinearMap.range (contractionLinear (dual f))) = 8) :
    ∃ q : Finset (Fin 8), q.card = 4 ∧ f q ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  have hz : contractionLinear (dual f) = 0 := by
    apply LinearMap.ext
    intro x
    funext s
    change (∑ i : Fin 8, if i ∈ s.1 then 0 else dual f (insert i s.1) * x i) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s.1
    · simp [hi]
    · have hc : (Finset.univ \ insert i s.1).card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_insert_of_notMem hi, s.2]
      simp [hi, dual, hn _ hc]
  rw [hz, LinearMap.range_zero, finrank_bot] at heff
  omega

theorem end_ranks_positive (f : Finset (Fin 8) → ZMod 2) (q : Finset (Fin 8))
    (hq : q.card = 4) (hf : f q ≠ 0) :
    1 ≤ (block f 0).rank ∧ 1 ≤ (block f 4).rank := by
  classical
  have hone : f q = 1 := by
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (f q) with hzero | hunit
    · exact False.elim (hf hzero)
    · exact hunit
  let rq : Grade 4 := ⟨q, hq⟩
  let e : Grade 0 := ⟨∅, by simp⟩
  let all : Grade 8 := ⟨Finset.univ, by simp⟩
  let cq : Grade 4 := ⟨Finset.univ \ q, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hq]⟩
  have h0 : (block f 0).submatrix (fun _ : Fin 1 => rq) (fun _ : Fin 1 => e) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [block, multiplication, rq, e, hq, hone]
  have h4 : (block f 4).submatrix (fun _ : Fin 1 => all) (fun _ : Fin 1 => cq) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [block, multiplication, all, cq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ q),
      hq, hone]
  have hr0 := Matrix.rank_submatrix_le (block f 0) (fun _ : Fin 1 => rq) (fun _ : Fin 1 => e)
  have hr4 := Matrix.rank_submatrix_le (block f 4) (fun _ : Fin 1 => all) (fun _ : Fin 1 => cq)
  rw [h0, Matrix.rank_one] at hr0
  rw [h4, Matrix.rank_one] at hr4
  simpa using And.intro hr0 hr4

end P07GradeEnds

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07GradeBlocksUpper
open P07GlobalUpper (multiplication)
open P07GradeBlocks

noncomputable def pickRow (s : Support) : Unit ⊕ Rows :=
  if h : s.card = 4 then .inr (.inl ⟨s,h⟩)
  else if h : s.card = 5 then .inr (.inr (.inl ⟨s,h⟩))
  else if h : s.card = 6 then .inr (.inr (.inr (.inl ⟨s,h⟩)))
  else if h : s.card = 7 then .inr (.inr (.inr (.inr (.inl ⟨s,h⟩))))
  else if h : s.card = 8 then .inr (.inr (.inr (.inr (.inr ⟨s,h⟩))))
  else .inl ()
noncomputable def pickCol (s : Support) : Unit ⊕ Cols :=
  if h : s.card = 0 then .inr (.inl ⟨s,h⟩)
  else if h : s.card = 1 then .inr (.inr (.inl ⟨s,h⟩))
  else if h : s.card = 2 then .inr (.inr (.inr (.inl ⟨s,h⟩)))
  else if h : s.card = 3 then .inr (.inr (.inr (.inr (.inl ⟨s,h⟩))))
  else if h : s.card = 4 then .inr (.inr (.inr (.inr (.inr ⟨s,h⟩))))
  else .inl ()

private theorem card_upper (s : Support) : s.card ≤ 8 := by
  simpa using Finset.card_le_univ s

private theorem row_chosen (s : Support) (h : 4 ≤ s.card) :
    ∃ r, pickRow s = Sum.inr r ∧ row r = s := by
  have hu := card_upper s
  interval_cases hs : s.card <;> simp_all [pickRow, row]

private theorem col_chosen (s : Support) (h : s.card ≤ 4) :
    ∃ c, pickCol s = Sum.inr c ∧ col c = s := by
  interval_cases hs : s.card <;> simp_all [pickCol, col]

private theorem row_missing (s : Support) (h : s.card < 4) : pickRow s = Sum.inl () := by
  have h4 : s.card ≠ 4 := by omega
  have h5 : s.card ≠ 5 := by omega
  have h6 : s.card ≠ 6 := by omega
  have h7 : s.card ≠ 7 := by omega
  have h8 : s.card ≠ 8 := by omega
  simp [pickRow, h4, h5, h6, h7, h8]

private theorem col_missing (s : Support) (h : 4 < s.card) : pickCol s = Sum.inl () := by
  have h0 : s.card ≠ 0 := by omega
  have h1 : s.card ≠ 1 := by omega
  have h2 : s.card ≠ 2 := by omega
  have h3 : s.card ≠ 3 := by omega
  have h4 : s.card ≠ 4 := by omega
  simp [pickCol, h0, h1, h2, h3, h4]

private theorem zero_of_card_ne (f : Support → F2) (o i : Support)
    (h : o.card ≠ i.card + 4) : multiplication f o i = 0 := by
  by_contra hn
  have hs : i ⊆ o ∧ (o \ i).card = 4 := by
    by_contra hc
    simp [multiplication, hc] at hn
  have hi : o ∩ i = i := Finset.inter_eq_right.mpr hs.1
  have hc := Finset.card_sdiff_add_card_inter o i
  rw [hi, hs.2] at hc
  omega

def extended (f : Support → F2) : Matrix (Unit ⊕ Rows) (Unit ⊕ Cols) F2 :=
  Matrix.fromBlocks 0 0 0 (diagonal f)

theorem full_eq_extended_submatrix (f : Support → F2) :
    multiplication f = (extended f).submatrix pickRow pickCol := by
  classical
  ext o i
  by_cases ho : 4 ≤ o.card
  · by_cases hi : i.card ≤ 4
    · obtain ⟨r, hr, hro⟩ := row_chosen o ho
      obtain ⟨c, hc, hci⟩ := col_chosen i hi
      rw [Matrix.submatrix_apply, hr, hc]
      simp only [extended, Matrix.fromBlocks_apply₂₂, ← submatrix_eq_diagonal,
        Matrix.submatrix_apply, hro, hci]
    · have hm := col_missing i (by omega)
      have hz : multiplication f o i = 0 := zero_of_card_ne f o i (by have := card_upper o; omega)
      cases hh : pickRow o <;> simp [Matrix.submatrix_apply, hm, extended, hz, hh]
  · have hm := row_missing o (by omega)
    have hz : multiplication f o i = 0 := zero_of_card_ne f o i (by omega)
    cases hh : pickCol i <;> simp [Matrix.submatrix_apply, hm, extended, hz, hh]

theorem grade_rank_exact (f : Support → F2) :
    (multiplication f).rank = (block f 0).rank + (block f 1).rank + (block f 2).rank +
      (block f 3).rank + (block f 4).rank := by
  classical
  have hlo := grade_rank_lower_bound f
  have hhi := Matrix.rank_submatrix_le (extended f) pickRow pickCol
  rw [← full_eq_extended_submatrix] at hhi
  simp only [extended, P07BlockRank.rank_block_diagonal, Matrix.rank_zero, zero_add,
    diagonal] at hhi
  omega

end P07GradeBlocksUpper

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07MultiplicationFormula
open P07GlobalUpper (multiplication)
open P07GradeBlocks
open P07PairingMultiplication (dual)

theorem effective_eight_rank_formula (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (dual f))) = 8) :
    (multiplication f).rank = 18 + (P07FourForm.pairing (dual f)).rank := by
  classical
  have c0 : Fintype.card (Grade 0) = 1 := by decide
  have c1 : Fintype.card (Grade 1) = 8 := by decide
  have c7 : Fintype.card (Grade 7) = 8 := by decide
  have c8 : Fintype.card (Grade 8) = 1 := by decide
  have h0hi := Matrix.rank_le_card_width (block f 0)
  have h1hi := Matrix.rank_le_card_width (block f 1)
  have h3hi := Matrix.rank_le_card_height (block f 3)
  have h4hi := Matrix.rank_le_card_height (block f 4)
  rw [c0] at h0hi
  rw [c1] at h1hi
  rw [c7] at h3hi
  rw [c8] at h4hi
  have h1lo := P07GradeContraction.grade_one_rank_ge_contraction f
  have h3lo := P07GradeContraction.grade_three_rank_ge_contraction f
  rw [heff] at h1lo h3lo
  obtain ⟨q, hq, hf⟩ := P07GradeEnds.nonzero_coefficient_of_effective f heff
  obtain ⟨h0lo, h4lo⟩ := P07GradeEnds.end_ranks_positive f q hq hf
  have h2 := P07GradePair.grade_two_rank_eq_pairing f
  rw [P07GradeBlocksUpper.grade_rank_exact]
  omega

end P07MultiplicationFormula

theorem solution (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8) :
    (P07GlobalUpper.multiplication f).rank = 18 +
      (P07FourForm.pairing (fun s => f (Finset.univ \ s))).rank := by
  exact P07MultiplicationFormula.effective_eight_rank_formula f heff

#print axioms solution
