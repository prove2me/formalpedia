-- Prove2me | solution 1 for HodgeComputer.DiagonalPermutation.VanishJ3Mu000002HevSliceS01
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T03:13:44.758222+00:00
-- url     : https://prove2.me/submissions/6ee84af5-4b0d-493a-9e1f-7c011acfa809

import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open MvPolynomial PolynomialEncoding.KroneckerCheck

open VanishJ3Mu000002

lemma hEleaf (s q t : ℤ) (n : ℤ) :
    MvPolynomial.eval (v3Int s q t) (MvPolynomial.C n) = n := by
  have h := (poly3ToIntRel s q t).rel_ofInt n
  have hC : (n : P3Z) = MvPolynomial.C n :=
    (map_intCast (MvPolynomial.C : ℤ →+* P3Z) n).symm
  dsimp only [poly3Ops, ringOps, intOps] at h
  rw [hC] at h
  exact h
lemma hEX0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) (MvPolynomial.X 0) = s := by
  simp [MvPolynomial.eval_X, v3Int]
lemma hEX1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) (MvPolynomial.X 1) = q := by
  simp [MvPolynomial.eval_X, v3Int]
lemma hEX2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) (MvPolynomial.X 2) = t := by
  simp [MvPolynomial.eval_X, v3Int]
lemma hEval_Lzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc0 = ILzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7) + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))) = (((2732730 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 91 + (4294290 : ℤ) * Int.pow s 39 * Int.pow q 39 * Int.pow t 66))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2732730)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 91 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4294290)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 66 (hEX2 s q t))))
lemma hEval_Lzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc1 = ILzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) = (((525525 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 53 + (825825 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 28))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825825)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 28 (hEX2 s q t))))
lemma hEval_Lzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc2 = ILzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((175175 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 29 + (275275 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (175175)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (275275)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Lzc3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc3 = ILzc3 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((325325 : ℤ) * Int.pow s 39 * Int.pow q 79 * Int.pow t 26 + (511225 : ℤ) * Int.pow s 52 * Int.pow q 79 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (325325)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (511225)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_Lzc4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc4 = ILzc4 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) = (((2732730 : ℤ) * Int.pow s 52 * Int.pow q 3 * Int.pow t 65 + (4294290 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 79))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2732730)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4294290)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 79 (hEX2 s q t))))
lemma hEval_Lzc5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc5 = ILzc5 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) = (((525525 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 27 + (825825 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 41))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825825)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 41 (hEX2 s q t))))
lemma hEval_Lzc6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc6 = ILzc6 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((175175 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 3 + (275275 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (175175)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (275275)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Lzc7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc7 = ILzc7 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((325325 : ℤ) * Int.pow s 39 * Int.pow q 55 * Int.pow t 26 + (511225 : ℤ) * Int.pow s 52 * Int.pow q 55 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (325325)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 55 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (511225)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 55 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_Lzc8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc8 = ILzc8 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((325325 : ℤ) * Int.pow s 65 * Int.pow q 43 + (511225 : ℤ) * Int.pow s 39 * Int.pow q 43 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (325325)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 43 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (511225)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 43 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_Lzc9 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc9 = ILzc9 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((325325 : ℤ) * Int.pow s 65 * Int.pow q 19 + (511225 : ℤ) * Int.pow s 39 * Int.pow q 19 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (325325)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (511225)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_Lzc10 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc10 = ILzc10 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 8))) = (((9249240 : ℤ) * Int.pow s 66 * Int.pow t 78 + (9249240 : ℤ) * Int.pow s 40 * Int.pow t 104))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (9249240)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 78 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (9249240)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 104 (hEX2 s q t))))
lemma hEval_Lzc11 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc11 = ILzc11 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))) = (((1778700 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 40 + (1778700 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 66))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1778700)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1778700)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 66 (hEX2 s q t))))
lemma hEval_Lzc12 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc12 = ILzc12 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))) = (((592900 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 16 + (592900 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 42))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (592900)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (592900)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))))
lemma hEval_Lzc13 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc13 = ILzc13 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((1101100 : ℤ) * Int.pow s 79 * Int.pow q 40 * Int.pow t 13 + (1101100 : ℤ) * Int.pow s 53 * Int.pow q 40 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1101100)) (E.rel_pow 79 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1101100)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_Lzc14 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc14 = ILzc14 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((1101100 : ℤ) * Int.pow s 79 * Int.pow q 16 * Int.pow t 13 + (1101100 : ℤ) * Int.pow s 53 * Int.pow q 16 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1101100)) (E.rel_pow 79 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1101100)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_Lzc15 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc15 = ILzc15 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7) + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))) = (((24594570 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 91 + (38648610 : ℤ) * Int.pow s 41 * Int.pow q 13 * Int.pow t 66))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (24594570)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 91 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (38648610)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 66 (hEX2 s q t))))
lemma hEval_Lzc16 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc16 = ILzc16 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) = (((525525 : ℤ) * Int.pow s 67 * Int.pow q 39 * Int.pow t 26 + (175175 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 52))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (175175)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))))
lemma hEval_Lzc17 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc17 = ILzc17 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((-275275 : ℤ) * Int.pow s 80 * Int.pow q 39 * Int.pow t 1 + (-825825 : ℤ) * Int.pow s 54 * Int.pow q 39 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-275275)) (E.rel_pow 80 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-825825)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_Lzc18 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc18 = ILzc18 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) = (((4729725 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 53 + (7432425 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 28))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4729725)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (7432425)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 28 (hEX2 s q t))))
lemma hEval_Lzc19 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc19 = ILzc19 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((1576575 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 29 + (2477475 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1576575)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2477475)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_Lzc20 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc20 = ILzc20 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) = (((24594570 : ℤ) * Int.pow s 54 * Int.pow q 1 * Int.pow t 65 + (38648610 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 79))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (24594570)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (38648610)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 79 (hEX2 s q t))))
lemma hEval_Lzc21 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc21 = ILzc21 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) = (((4729725 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 27 + (7432425 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 41))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4729725)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (7432425)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 41 (hEX2 s q t))))
lemma hEval_Lzc22 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc22 = ILzc22 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((1576575 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 3 + (2477475 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1576575)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2477475)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_Lzc23 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc23 = ILzc23 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((2927925 : ℤ) * Int.pow s 41 * Int.pow q 53 * Int.pow t 26 + (4601025 : ℤ) * Int.pow s 54 * Int.pow q 53 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2927925)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4601025)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_Lzc24 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc24 = ILzc24 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((2927925 : ℤ) * Int.pow s 67 * Int.pow q 41 + (4601025 : ℤ) * Int.pow s 41 * Int.pow q 41 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (2927925)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4601025)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_Lzc25 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc25 = ILzc25 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 3 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-175175 : ℤ) * Int.pow s 93 * Int.pow q 3 + (-525525 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-175175)) (E.rel_pow 93 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-525525)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_Lzc26 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc26 = ILzc26 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((275275 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 14 + (-275275 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (275275)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-275275)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_Lzc27 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc27 = ILzc27 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((2927925 : ℤ) * Int.pow s 41 * Int.pow q 29 * Int.pow t 26 + (4601025 : ℤ) * Int.pow s 54 * Int.pow q 29 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2927925)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4601025)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_Lzc28 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc28 = ILzc28 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((2927925 : ℤ) * Int.pow s 67 * Int.pow q 17 + (4601025 : ℤ) * Int.pow s 41 * Int.pow q 17 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (2927925)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4601025)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_Lzc29 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc29 = ILzc29 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1656200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (2602600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((1656200 : ℤ) * Int.pow s 29 * Int.pow q 52 * Int.pow t 39 + (2602600 : ℤ) * Int.pow s 42 * Int.pow q 52 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1656200)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2602600)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_Lzc30 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc30 = ILzc30 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2484300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (3253250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((2484300 : ℤ) * Int.pow s 55 * Int.pow q 40 * Int.pow t 13 + (3253250 : ℤ) * Int.pow s 29 * Int.pow q 40 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2484300)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (3253250)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_Lzc31 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc31 = ILzc31 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1022450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-828100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((-1022450 : ℤ) * Int.pow s 42 * Int.pow q 40 * Int.pow t 2 + (-828100 : ℤ) * Int.pow s 55 * Int.pow q 16 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1022450)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-828100)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_Lzc32 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc32 = ILzc32 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (650650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (3067350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((650650 : ℤ) * Int.pow s 29 * Int.pow q 16 * Int.pow t 27 + (3067350 : ℤ) * Int.pow s 42 * Int.pow q 16 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (650650)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (3067350)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_Lzc33 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc33 = ILzc33 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1301300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (2044900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) = (((1301300 : ℤ) * Int.pow s 55 * Int.pow q 4 * Int.pow t 1 + (2044900 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 15))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1301300)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2044900)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))))
lemma hEval_Lzc34 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc34 = ILzc34 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (875875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) = (((-175175 : ℤ) * Int.pow s 69 * Int.pow q 13 * Int.pow t 26 + (875875 : ℤ) * Int.pow s 43 * Int.pow q 13 * Int.pow t 52))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-175175)) (E.rel_pow 69 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (875875)) (E.rel_pow 43 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))))
lemma hEval_Lzc35 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc35 = ILzc35 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((825825 : ℤ) * Int.pow s 82 * Int.pow q 13 * Int.pow t 1 + (2477475 : ℤ) * Int.pow s 56 * Int.pow q 13 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825825)) (E.rel_pow 82 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2477475)) (E.rel_pow 56 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_Lzc36 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc36 = ILzc36 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 1 + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((525525 : ℤ) * Int.pow s 95 * Int.pow q 1 + (1576575 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 95 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1576575)) (E.rel_pow 69 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_Lzc37 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc37 = ILzc37 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1926925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((275275 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 14 + (1926925 : ℤ) * Int.pow s 43 * Int.pow q 1 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (275275)) (E.rel_pow 69 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1926925)) (E.rel_pow 43 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_Lzc38 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc38 = ILzc38 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((216432216 : ℤ) * Int.pow s 31 * Int.pow t 65 + (41621580 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (216432216)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (41621580)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_Lzc39 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc39 = ILzc39 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3))) = (((13873860 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 3 + (25765740 : ℤ) * Int.pow s 44 * Int.pow q 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (13873860)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (25765740)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))))
lemma hEval_Lzc40 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc40 = ILzc40 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((25765740 : ℤ) * Int.pow s 44 * Int.pow q 16 + (27327300 : ℤ) * Int.pow s 32 * Int.pow q 39 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (25765740)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (27327300)) (E.rel_pow 32 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_Lzc41 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc41 = ILzc41 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (7 + 13 * 5))) = (((21471450 : ℤ) * Int.pow s 32 * Int.pow q 3 * Int.pow t 1 + (9249240 : ℤ) * Int.pow s 72))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (21471450)) (E.rel_pow 32 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (hEleaf s q t (9249240)) (E.rel_pow 72 (hEX0 s q t))))
lemma hEval_Lzc42 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc42 = ILzc42 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (7 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (8 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((27747720 : ℤ) * Int.pow s 46 * Int.pow t 26 + (16396380 : ℤ) * Int.pow s 34 * Int.pow q 13 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (27747720)) (E.rel_pow 46 (hEX0 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (16396380)) (E.rel_pow 34 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_Lzc43 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzc43 = ILzc43 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) (MvPolynomial.C (12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (8 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1) = ((12882870 : ℤ) * Int.pow s 34 * Int.pow q 1 * Int.pow t 1)
  exact (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (12882870)) (E.rel_pow 34 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t)))
lemma hEval_Lzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzg0 = ILzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PLzc0 + PLzc1) + PLzc2) + PLzc3) + PLzc4) + PLzc5) + PLzc6) + PLzc7)) = ((((((((ILzc0 s q t + ILzc1 s q t) + ILzc2 s q t) + ILzc3 s q t) + ILzc4 s q t) + ILzc5 s q t) + ILzc6 s q t) + ILzc7 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzc0, hEval_Lzc1, hEval_Lzc2, hEval_Lzc3, hEval_Lzc4, hEval_Lzc5, hEval_Lzc6, hEval_Lzc7]
lemma hEval_Lzg1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzg1 = ILzg1 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PLzc8 + PLzc9) + PLzc10) + PLzc11) + PLzc12) + PLzc13) + PLzc14) + PLzc15)) = ((((((((ILzc8 s q t + ILzc9 s q t) + ILzc10 s q t) + ILzc11 s q t) + ILzc12 s q t) + ILzc13 s q t) + ILzc14 s q t) + ILzc15 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzc8, hEval_Lzc9, hEval_Lzc10, hEval_Lzc11, hEval_Lzc12, hEval_Lzc13, hEval_Lzc14, hEval_Lzc15]
lemma hEval_Lzg2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzg2 = ILzg2 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PLzc16 + PLzc17) + PLzc18) + PLzc19) + PLzc20) + PLzc21) + PLzc22) + PLzc23)) = ((((((((ILzc16 s q t + ILzc17 s q t) + ILzc18 s q t) + ILzc19 s q t) + ILzc20 s q t) + ILzc21 s q t) + ILzc22 s q t) + ILzc23 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzc16, hEval_Lzc17, hEval_Lzc18, hEval_Lzc19, hEval_Lzc20, hEval_Lzc21, hEval_Lzc22, hEval_Lzc23]
lemma hEval_Lzg3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzg3 = ILzg3 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PLzc24 + PLzc25) + PLzc26) + PLzc27) + PLzc28) + PLzc29) + PLzc30) + PLzc31)) = ((((((((ILzc24 s q t + ILzc25 s q t) + ILzc26 s q t) + ILzc27 s q t) + ILzc28 s q t) + ILzc29 s q t) + ILzc30 s q t) + ILzc31 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzc24, hEval_Lzc25, hEval_Lzc26, hEval_Lzc27, hEval_Lzc28, hEval_Lzc29, hEval_Lzc30, hEval_Lzc31]
lemma hEval_Lzg4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzg4 = ILzg4 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PLzc32 + PLzc33) + PLzc34) + PLzc35) + PLzc36) + PLzc37) + PLzc38) + PLzc39)) = ((((((((ILzc32 s q t + ILzc33 s q t) + ILzc34 s q t) + ILzc35 s q t) + ILzc36 s q t) + ILzc37 s q t) + ILzc38 s q t) + ILzc39 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzc32, hEval_Lzc33, hEval_Lzc34, hEval_Lzc35, hEval_Lzc36, hEval_Lzc37, hEval_Lzc38, hEval_Lzc39]
lemma hEval_Lzg5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLzg5 = ILzg5 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((PLzc40 + PLzc41) + PLzc42) + PLzc43)) = ((((ILzc40 s q t + ILzc41 s q t) + ILzc42 s q t) + ILzc43 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzc40, hEval_Lzc41, hEval_Lzc42, hEval_Lzc43]
lemma hEval_Lz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PLz = ILz s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((PLzg0 + PLzg1) + PLzg2) + PLzg3) + PLzg4) + PLzg5)) = ((((((ILzg0 s q t + ILzg1 s q t) + ILzg2 s q t) + ILzg3 s q t) + ILzg4 s q t) + ILzg5 s q t))
  simp only [MvPolynomial.eval_add, hEval_Lzg0, hEval_Lzg1, hEval_Lzg2, hEval_Lzg3, hEval_Lzg4, hEval_Lzg5]
lemma hEval_Fzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc0 = IFzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6))) = (((1001 : ℤ) * Int.pow s 78 + (1001 : ℤ) * Int.pow t 78))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 78 (hEX0 s q t))) (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 78 (hEX2 s q t))))
lemma hEval_Fzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc1 = IFzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((1001 : ℤ) * Int.pow t 6 + (385 : ℤ) * Int.pow q 26 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 6 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_Fzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc2 = IFzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))) = (((385 : ℤ) * Int.pow q 26 * Int.pow t 16 + (1001 : ℤ) * Int.pow q 78))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 78 (hEX1 s q t))))
lemma hEval_Fzc3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc3 = IFzc3 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((715 : ℤ) * Int.pow s 13 * Int.pow q 40 * Int.pow t 13 + (455 : ℤ) * Int.pow q 40 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_Fzc4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc4 = IFzc4 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((385 : ℤ) * Int.pow s 39 * Int.pow q 2 * Int.pow t 1 + (385 : ℤ) * Int.pow s 13 * Int.pow q 2 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_Fzc5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc5 = IFzc5 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((715 : ℤ) * Int.pow s 13 * Int.pow q 16 * Int.pow t 13 + (455 : ℤ) * Int.pow q 16 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 13 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_Fzc6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc6 = IFzc6 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((1001 : ℤ) * Int.pow q 6 + (455 : ℤ) * Int.pow s 1 * Int.pow q 39 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 6 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_Fzc7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc7 = IFzc7 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3)) = (((715 : ℤ) * Int.pow s 14 * Int.pow q 39 * Int.pow t 1 + (455 : ℤ) * Int.pow s 27 * Int.pow q 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 14 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))))
lemma hEval_Fzc8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc8 = IFzc8 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((715 : ℤ) * Int.pow s 1 * Int.pow q 3 * Int.pow t 14 + (385 : ℤ) * Int.pow s 41 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 1 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_Fzc9 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc9 = IFzc9 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((385 : ℤ) * Int.pow s 15 * Int.pow t 39 + (455 : ℤ) * Int.pow s 3 * Int.pow q 13 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (385)) (E.rel_pow 15 (hEX0 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_Fzc10 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc10 = IFzc10 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1)) = (((715 : ℤ) * Int.pow s 16 * Int.pow q 13 * Int.pow t 1 + (455 : ℤ) * Int.pow s 29 * Int.pow q 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 16 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (455)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))))
lemma hEval_Fzc11 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzc11 = IFzc11 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6)) = (((715 : ℤ) * Int.pow s 3 * Int.pow q 1 * Int.pow t 14 + (1001 : ℤ) * Int.pow s 6))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (715)) (E.rel_pow 3 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (hEleaf s q t (1001)) (E.rel_pow 6 (hEX0 s q t))))
lemma hEval_Fzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzg0 = IFzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((PFzc0 + PFzc1) + PFzc2) + PFzc3) + PFzc4) + PFzc5) + PFzc6) + PFzc7)) = ((((((((IFzc0 s q t + IFzc1 s q t) + IFzc2 s q t) + IFzc3 s q t) + IFzc4 s q t) + IFzc5 s q t) + IFzc6 s q t) + IFzc7 s q t))
  simp only [MvPolynomial.eval_add, hEval_Fzc0, hEval_Fzc1, hEval_Fzc2, hEval_Fzc3, hEval_Fzc4, hEval_Fzc5, hEval_Fzc6, hEval_Fzc7]
lemma hEval_Fzg1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFzg1 = IFzg1 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((PFzc8 + PFzc9) + PFzc10) + PFzc11)) = ((((IFzc8 s q t + IFzc9 s q t) + IFzc10 s q t) + IFzc11 s q t))
  simp only [MvPolynomial.eval_add, hEval_Fzc8, hEval_Fzc9, hEval_Fzc10, hEval_Fzc11]
lemma hEval_Fz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PFz = IFz s q t := by
  show MvPolynomial.eval (v3Int s q t) ((PFzg0 + PFzg1)) = ((IFzg0 s q t + IFzg1 s q t))
  simp only [MvPolynomial.eval_add, hEval_Fzg0, hEval_Fzg1]
lemma hEval_qzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Pqzc0 = Iqzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (27300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (21450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((27300 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 13 + (21450 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (27300)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (21450)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_qzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Pqzc1 = Iqzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (9240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (27720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((9240 : ℤ) * Int.pow s 66 + (27720 : ℤ) * Int.pow s 40 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (9240)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (27720)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_qzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Pqzc2 = Iqzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (16380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (12870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((16380 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 13 + (12870 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (16380)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (12870)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_qzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Pqzg0 = Iqzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) (((Pqzc0 + Pqzc1) + Pqzc2)) = (((Iqzc0 s q t + Iqzc1 s q t) + Iqzc2 s q t))
  simp only [MvPolynomial.eval_add, hEval_qzc0, hEval_qzc1, hEval_qzc2]
lemma hEval_qz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Pqz = Iqz s q t := by
  show MvPolynomial.eval (v3Int s q t) (Pqzg0) = (Iqzg0 s q t)
  simp only [MvPolynomial.eval_add, hEval_qzg0]
lemma hEval_rzc0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc0 = Irzc0 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7))) = (((-27327300 : ℤ) * Int.pow s 104 * Int.pow q 39 * Int.pow t 13 + (-24594570 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 91))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-27327300)) (E.rel_pow 104 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-24594570)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 91 (hEX2 s q t))))
lemma hEval_rzc1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc1 = Irzc1 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))) = (((4294290 : ℤ) * Int.pow s 39 * Int.pow q 39 * Int.pow t 66 + (-27327300 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 19))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4294290)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 66 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-27327300)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 19 (hEX2 s q t))))
lemma hEval_rzc2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc2 = Irzc2 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-9984975 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) = (((-9984975 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 53 + (825825 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 28))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9984975)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (825825)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 28 (hEX2 s q t))))
lemma hEval_rzc3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc3 = Irzc3 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-10335325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-10335325 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 29 + (275275 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10335325)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (275275)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 65 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_rzc4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc4 = Irzc4 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 9) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-27327300 : ℤ) * Int.pow s 26 * Int.pow q 117 * Int.pow t 13 + (-19194175 : ℤ) * Int.pow s 39 * Int.pow q 79 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-27327300)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 117 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-19194175)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_rzc5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc5 = Irzc5 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) = (((511225 : ℤ) * Int.pow s 52 * Int.pow q 79 * Int.pow t 1 + (-12421500 : ℤ) * Int.pow s 26 * Int.pow q 79 * Int.pow t 15))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (511225)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12421500)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))))
lemma hEval_rzc6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc6 = Irzc6 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))) = (((-10510500 : ℤ) * Int.pow s 65 * Int.pow q 41 * Int.pow t 14 + (-10510500 : ℤ) * Int.pow s 39 * Int.pow q 41 * Int.pow t 16))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10510500)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10510500)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))))
lemma hEval_rzc7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc7 = Irzc7 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((2732730 : ℤ) * Int.pow s 52 * Int.pow q 3 * Int.pow t 65 + (-21471450 : ℤ) * Int.pow s 104 * Int.pow q 3 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2732730)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-21471450)) (E.rel_pow 104 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc8 = Irzc8 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-17177160 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 7)) = (((-17177160 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 79 + (-21471450 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 7))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-17177160)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 79 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-21471450)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 7 (hEX2 s q t))))
lemma hEval_rzc9 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc9 = Irzc9 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) = (((525525 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 27 + (-7432425 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 41))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (525525)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-7432425)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 41 (hEX2 s q t))))
lemma hEval_rzc10 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc10 = Irzc10 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-7982975 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) = (((175175 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 3 + (-7982975 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (175175)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-7982975)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))))
lemma hEval_rzc11 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc11 = Irzc11 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-19194175 : ℤ) * Int.pow s 39 * Int.pow q 55 * Int.pow t 26 + (511225 : ℤ) * Int.pow s 52 * Int.pow q 55 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-19194175)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 55 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (511225)) (E.rel_pow 52 (hEX0 s q t))) (E.rel_pow 55 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc12 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc12 = Irzc12 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-12421500 : ℤ) * Int.pow s 26 * Int.pow q 55 * Int.pow t 15 + (-21471450 : ℤ) * Int.pow s 26 * Int.pow q 81 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12421500)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 55 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-21471450)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 81 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc13 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc13 = Irzc13 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((325325 : ℤ) * Int.pow s 65 * Int.pow q 43 + (-14825525 : ℤ) * Int.pow s 39 * Int.pow q 43 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (325325)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 43 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-14825525)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 43 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_rzc14 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc14 = Irzc14 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((-9759750 : ℤ) * Int.pow s 26 * Int.pow q 43 * Int.pow t 3 + (-8258250 : ℤ) * Int.pow s 65 * Int.pow q 5 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9759750)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 43 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-8258250)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 5 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_rzc15 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc15 = Irzc15 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1))) = (((-8258250 : ℤ) * Int.pow s 39 * Int.pow q 5 * Int.pow t 4 + (325325 : ℤ) * Int.pow s 65 * Int.pow q 19))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-8258250)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 5 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (325325)) (E.rel_pow 65 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))))
lemma hEval_rzc16 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc16 = Irzc16 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((-14825525 : ℤ) * Int.pow s 39 * Int.pow q 19 * Int.pow t 14 + (-9759750 : ℤ) * Int.pow s 26 * Int.pow q 19 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-14825525)) (E.rel_pow 39 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9759750)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_rzc17 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc17 = Irzc17 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-27327300 : ℤ) * Int.pow s 26 * Int.pow q 45 * Int.pow t 13 + (-21471450 : ℤ) * Int.pow s 26 * Int.pow q 9 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-27327300)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 45 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-21471450)) (E.rel_pow 26 (hEX0 s q t))) (E.rel_pow 9 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc18 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc18 = Irzc18 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 11) + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 9) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-9249240 : ℤ) * Int.pow s 144 + (-27747720 : ℤ) * Int.pow s 118 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (hEleaf s q t (-9249240)) (E.rel_pow 144 (hEX0 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-27747720)) (E.rel_pow 118 (hEX0 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_rzc19 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc19 = Irzc19 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-18498480 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 8) + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 6)) = (((-18498480 : ℤ) * Int.pow s 40 * Int.pow t 104 + (-9249240 : ℤ) * Int.pow s 66 * Int.pow t 6))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-18498480)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 104 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-9249240)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 6 (hEX2 s q t))))
lemma hEval_rzc20 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc20 = Irzc20 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 2) + MvPolynomial.C (-1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((-27747720 : ℤ) * Int.pow s 40 * Int.pow t 32 + (-1778700 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-27747720)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 32 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1778700)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_rzc21 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc21 = Irzc21 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-8893500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-2964500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))) = (((-8893500 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 66 + (-2964500 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 16))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-8893500)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 66 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-2964500)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))))
lemma hEval_rzc22 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc22 = Irzc22 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-10079300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))) = (((-10079300 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 42 + (-9249240 : ℤ) * Int.pow s 66 * Int.pow q 78))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10079300)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 42 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-9249240)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 78 (hEX1 s q t))))
lemma hEval_rzc23 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc23 = Irzc23 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((-27747720 : ℤ) * Int.pow s 40 * Int.pow q 78 * Int.pow t 26 + (-12421500 : ℤ) * Int.pow s 27 * Int.pow q 78 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-27747720)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 78 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12421500)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 78 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_rzc24 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc24 = Irzc24 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-19519500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((-19519500 : ℤ) * Int.pow s 40 * Int.pow q 78 * Int.pow t 14 + (-5505500 : ℤ) * Int.pow s 79 * Int.pow q 40 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-19519500)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 78 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-5505500)) (E.rel_pow 79 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_rzc25 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc25 = Irzc25 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((-18718700 : ℤ) * Int.pow s 53 * Int.pow q 40 * Int.pow t 39 + (-4204200 : ℤ) * Int.pow s 66 * Int.pow q 40 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-18718700)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4204200)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_rzc26 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc26 = Irzc26 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2) + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-12612600 : ℤ) * Int.pow s 40 * Int.pow q 40 * Int.pow t 28 + (-3557400 : ℤ) * Int.pow s 105 * Int.pow q 2 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12612600)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 28 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-3557400)) (E.rel_pow 105 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc27 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc27 = Irzc27 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((-10672200 : ℤ) * Int.pow s 79 * Int.pow q 2 * Int.pow t 27 + (-3557400 : ℤ) * Int.pow s 79 * Int.pow q 2 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10672200)) (E.rel_pow 79 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-3557400)) (E.rel_pow 79 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_rzc28 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc28 = Irzc28 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((-10672200 : ℤ) * Int.pow s 53 * Int.pow q 2 * Int.pow t 29 + (-5505500 : ℤ) * Int.pow s 79 * Int.pow q 16 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10672200)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-5505500)) (E.rel_pow 79 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_rzc29 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc29 = Irzc29 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((-18718700 : ℤ) * Int.pow s 53 * Int.pow q 16 * Int.pow t 39 + (-4204200 : ℤ) * Int.pow s 66 * Int.pow q 16 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-18718700)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4204200)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_rzc30 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc30 = Irzc30 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2) + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((-12612600 : ℤ) * Int.pow s 40 * Int.pow q 16 * Int.pow t 28 + (-12421500 : ℤ) * Int.pow s 53 * Int.pow q 42 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12612600)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 28 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12421500)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 42 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_rzc31 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc31 = Irzc31 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-29279250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((-29279250 : ℤ) * Int.pow s 27 * Int.pow q 42 * Int.pow t 27 + (-15336750 : ℤ) * Int.pow s 40 * Int.pow q 42 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-29279250)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 42 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-15336750)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 42 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_rzc32 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc32 = Irzc32 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-9249240 : ℤ) * Int.pow s 66 * Int.pow q 6 + (-27747720 : ℤ) * Int.pow s 40 * Int.pow q 6 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-9249240)) (E.rel_pow 66 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-27747720)) (E.rel_pow 40 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_rzc33 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc33 = Irzc33 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) = (((-9759750 : ℤ) * Int.pow s 53 * Int.pow q 6 * Int.pow t 1 + (-15336750 : ℤ) * Int.pow s 27 * Int.pow q 6 * Int.pow t 15))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9759750)) (E.rel_pow 53 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-15336750)) (E.rel_pow 27 (hEX0 s q t))) (E.rel_pow 6 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))))
lemma hEval_rzc34 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc34 = Irzc34 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (8198190 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7))) = (((-16396380 : ℤ) * Int.pow s 106 * Int.pow q 13 * Int.pow t 13 + (8198190 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 91))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-16396380)) (E.rel_pow 106 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (8198190)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 91 (hEX2 s q t))))
lemma hEval_rzc35 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc35 = Irzc35 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))) = (((38648610 : ℤ) * Int.pow s 41 * Int.pow q 13 * Int.pow t 66 + (-16396380 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 19))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (38648610)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 66 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-16396380)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 19 (hEX2 s q t))))
lemma hEval_rzc36 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc36 = Irzc36 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-14189175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-22947925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) = (((-14189175 : ℤ) * Int.pow s 67 * Int.pow q 39 * Int.pow t 26 + (-22947925 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 52))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-14189175)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-22947925)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))))
lemma hEval_rzc37 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc37 = Irzc37 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-6881875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-20645625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((-6881875 : ℤ) * Int.pow s 80 * Int.pow q 39 * Int.pow t 1 + (-20645625 : ℤ) * Int.pow s 54 * Int.pow q 39 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-6881875)) (E.rel_pow 80 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-20645625)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_rzc38 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc38 = Irzc38 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) = (((-1576575 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 53 + (7432425 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 28))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-1576575)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 53 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (7432425)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 28 (hEX2 s q t))))
lemma hEval_rzc39 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc39 = Irzc39 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-4729725 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 29 + (2477475 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4729725)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 29 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2477475)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 39 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_rzc40 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc40 = Irzc40 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))) = (((-16396380 : ℤ) * Int.pow s 28 * Int.pow q 91 * Int.pow t 13 + (24594570 : ℤ) * Int.pow s 54 * Int.pow q 1 * Int.pow t 65))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-16396380)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 91 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (24594570)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 65 (hEX2 s q t))))
lemma hEval_rzc41 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc41 = Irzc41 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) = (((-12882870 : ℤ) * Int.pow s 106 * Int.pow q 1 * Int.pow t 1 + (25765740 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 79))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12882870)) (E.rel_pow 106 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (25765740)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 79 (hEX2 s q t))))
lemma hEval_rzc42 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc42 = Irzc42 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 7 + MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((-12882870 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 7 + (4729725 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12882870)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 7 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4729725)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_rzc43 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc43 = Irzc43 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3) + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((2477475 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 41 + (1576575 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (2477475)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 41 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (1576575)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_rzc44 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc44 = Irzc44 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-2477475 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 17 + (-8783775 : ℤ) * Int.pow s 41 * Int.pow q 53 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-2477475)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 27 (hEX1 s q t))) (E.rel_pow 17 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-8783775)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_rzc45 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc45 = Irzc45 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) = (((4601025 : ℤ) * Int.pow s 54 * Int.pow q 53 * Int.pow t 1 + (-7452900 : ℤ) * Int.pow s 28 * Int.pow q 53 * Int.pow t 15))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4601025)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-7452900)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 53 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))))
lemma hEval_rzc46 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc46 = Irzc46 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((-12882870 : ℤ) * Int.pow s 28 * Int.pow q 79 * Int.pow t 1 + (-6306300 : ℤ) * Int.pow s 67 * Int.pow q 15 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12882870)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 79 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-6306300)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 15 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_rzc47 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc47 = Irzc47 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3))) = (((-6306300 : ℤ) * Int.pow s 41 * Int.pow q 15 * Int.pow t 16 + (2927925 : ℤ) * Int.pow s 67 * Int.pow q 41))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-6306300)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 15 (hEX1 s q t))) (E.rel_pow 16 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (2927925)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))))
lemma hEval_rzc48 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc48 = Irzc48 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((-4601025 : ℤ) * Int.pow s 41 * Int.pow q 41 * Int.pow t 14 + (-5855850 : ℤ) * Int.pow s 28 * Int.pow q 41 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4601025)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-5855850)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 41 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_rzc49 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc49 = Irzc49 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-4379375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 3 + MvPolynomial.C (-13138125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-4379375 : ℤ) * Int.pow s 93 * Int.pow q 3 + (-13138125 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-4379375)) (E.rel_pow 93 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-13138125)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_rzc50 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc50 = Irzc50 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-14589575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-28353325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) = (((-14589575 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 14 + (-28353325 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-14589575)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-28353325)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))))
lemma hEval_rzc51 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc51 = Irzc51 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 4)) = (((-4954950 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 2 + (-4954950 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 4))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4954950)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4954950)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 3 (hEX1 s q t))) (E.rel_pow 4 (hEX2 s q t))))
lemma hEval_rzc52 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc52 = Irzc52 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-8783775 : ℤ) * Int.pow s 41 * Int.pow q 29 * Int.pow t 26 + (4601025 : ℤ) * Int.pow s 54 * Int.pow q 29 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-8783775)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (4601025)) (E.rel_pow 54 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc53 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc53 = Irzc53 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1))) = (((-7452900 : ℤ) * Int.pow s 28 * Int.pow q 29 * Int.pow t 15 + (2927925 : ℤ) * Int.pow s 67 * Int.pow q 17))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-7452900)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 29 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (2927925)) (E.rel_pow 67 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))))
lemma hEval_rzc54 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc54 = Irzc54 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((-4601025 : ℤ) * Int.pow s 41 * Int.pow q 17 * Int.pow t 14 + (-5855850 : ℤ) * Int.pow s 28 * Int.pow q 17 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-4601025)) (E.rel_pow 41 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-5855850)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 17 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_rzc55 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc55 = Irzc55 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-16396380 : ℤ) * Int.pow s 28 * Int.pow q 19 * Int.pow t 13 + (-12882870 : ℤ) * Int.pow s 28 * Int.pow q 7 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-16396380)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 19 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12882870)) (E.rel_pow 28 (hEX0 s q t))) (E.rel_pow 7 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc56 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc56 = Irzc56 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 8) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-14229600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((-3557400 : ℤ) * Int.pow s 107 * Int.pow t 13 + (-14229600 : ℤ) * Int.pow s 81 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-3557400)) (E.rel_pow 107 (hEX0 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-14229600)) (E.rel_pow 81 (hEX0 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_rzc57 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc57 = Irzc57 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-18218200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) = (((-10672200 : ℤ) * Int.pow s 55 * Int.pow t 65 + (-18218200 : ℤ) * Int.pow s 29 * Int.pow q 52 * Int.pow t 39))
  exact (E.rel_add (E.rel_mul (E.rel_mul (hEleaf s q t (-10672200)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 65 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-18218200)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))))
lemma hEval_rzc58 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc58 = Irzc58 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-28628600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-9937200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) = (((-28628600 : ℤ) * Int.pow s 42 * Int.pow q 52 * Int.pow t 14 + (-9937200 : ℤ) * Int.pow s 55 * Int.pow q 40 * Int.pow t 13))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-28628600)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 52 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9937200)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))))
lemma hEval_rzc59 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc59 = Irzc59 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-22122100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-10224500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) = (((-22122100 : ℤ) * Int.pow s 29 * Int.pow q 40 * Int.pow t 27 + (-10224500 : ℤ) * Int.pow s 42 * Int.pow q 40 * Int.pow t 2))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-22122100)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10224500)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))))
lemma hEval_rzc60 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc60 = Irzc60 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-8281000 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-20820800 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((-8281000 : ℤ) * Int.pow s 55 * Int.pow q 16 * Int.pow t 13 + (-20820800 : ℤ) * Int.pow s 29 * Int.pow q 16 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-8281000)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-20820800)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_rzc61 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc61 = Irzc61 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-12269400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-14314300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-12269400 : ℤ) * Int.pow s 42 * Int.pow q 16 * Int.pow t 2 + (-14314300 : ℤ) * Int.pow s 55 * Int.pow q 4 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-12269400)) (E.rel_pow 42 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-14314300)) (E.rel_pow 55 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc62 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc62 = Irzc62 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-22493900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (-10685675 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) = (((-22493900 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 15 + (-10685675 : ℤ) * Int.pow s 69 * Int.pow q 13 * Int.pow t 26))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-22493900)) (E.rel_pow 29 (hEX0 s q t))) (E.rel_pow 4 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-10685675)) (E.rel_pow 69 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))))
lemma hEval_rzc63 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc63 = Irzc63 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-18043025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-5780775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) = (((-18043025 : ℤ) * Int.pow s 43 * Int.pow q 13 * Int.pow t 52 + (-5780775 : ℤ) * Int.pow s 82 * Int.pow q 13 * Int.pow t 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-18043025)) (E.rel_pow 43 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 52 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-5780775)) (E.rel_pow 82 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))))
lemma hEval_rzc64 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc64 = Irzc64 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-17342325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-3678675 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 1)) = (((-17342325 : ℤ) * Int.pow s 56 * Int.pow q 13 * Int.pow t 27 + (-3678675 : ℤ) * Int.pow s 95 * Int.pow q 1))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-17342325)) (E.rel_pow 56 (hEX0 s q t))) (E.rel_pow 13 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (-3678675)) (E.rel_pow 95 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))))
lemma hEval_rzc65 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc65 = Irzc65 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-11036025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-11286275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((-11036025 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 26 + (-11286275 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-11036025)) (E.rel_pow 69 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 26 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-11286275)) (E.rel_pow 69 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_rzc66 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc66 = Irzc66 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-22847825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))) = (((-22847825 : ℤ) * Int.pow s 43 * Int.pow q 1 * Int.pow t 40 + (216432216 : ℤ) * Int.pow s 31 * Int.pow t 65))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-22847825)) (E.rel_pow 43 (hEX0 s q t))) (E.rel_pow 1 (hEX1 s q t))) (E.rel_pow 40 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (216432216)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 65 (hEX2 s q t))))
lemma hEval_rzc67 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc67 = Irzc67 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-11711700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) = (((-7452900 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 39 + (-11711700 : ℤ) * Int.pow s 44 * Int.pow q 26 * Int.pow t 14))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-7452900)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 39 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-11711700)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 14 (hEX2 s q t))))
lemma hEval_rzc68 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc68 = Irzc68 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) = (((41621580 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 27 + (13873860 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 3))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (41621580)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (13873860)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 26 (hEX1 s q t))) (E.rel_pow 3 (hEX2 s q t))))
lemma hEval_rzc69 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc69 = Irzc69 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-17567550 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) = (((-7452900 : ℤ) * Int.pow s 57 * Int.pow q 14 * Int.pow t 13 + (-17567550 : ℤ) * Int.pow s 31 * Int.pow q 14 * Int.pow t 27))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-7452900)) (E.rel_pow 57 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 13 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-17567550)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 27 (hEX2 s q t))))
lemma hEval_rzc70 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc70 = Irzc70 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3))) = (((-9202050 : ℤ) * Int.pow s 44 * Int.pow q 14 * Int.pow t 2 + (25765740 : ℤ) * Int.pow s 44 * Int.pow q 40))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9202050)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 14 (hEX1 s q t))) (E.rel_pow 2 (hEX2 s q t))) (E.rel_mul (E.rel_mul (hEleaf s q t (25765740)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 40 (hEX1 s q t))))
lemma hEval_rzc71 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc71 = Irzc71 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) ((MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) = (((-5855850 : ℤ) * Int.pow s 57 * Int.pow q 2 * Int.pow t 1 + (-9202050 : ℤ) * Int.pow s 31 * Int.pow q 2 * Int.pow t 15))
  exact (E.rel_add (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-5855850)) (E.rel_pow 57 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 1 (hEX2 s q t))) (E.rel_mul (E.rel_mul (E.rel_mul (hEleaf s q t (-9202050)) (E.rel_pow 31 (hEX0 s q t))) (E.rel_pow 2 (hEX1 s q t))) (E.rel_pow 15 (hEX2 s q t))))
lemma hEval_rzc72 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przc72 = Irzc72 s q t := by
  have E := poly3ToIntRel s q t
  show MvPolynomial.eval (v3Int s q t) (MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1)) = ((25765740 : ℤ) * Int.pow s 44 * Int.pow q 16)
  exact (E.rel_mul (E.rel_mul (hEleaf s q t (25765740)) (E.rel_pow 44 (hEX0 s q t))) (E.rel_pow 16 (hEX1 s q t)))
lemma hEval_rzg0 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg0 = Irzg0 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc0 + Przc1) + Przc2) + Przc3) + Przc4) + Przc5) + Przc6) + Przc7)) = ((((((((Irzc0 s q t + Irzc1 s q t) + Irzc2 s q t) + Irzc3 s q t) + Irzc4 s q t) + Irzc5 s q t) + Irzc6 s q t) + Irzc7 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc0, hEval_rzc1, hEval_rzc2, hEval_rzc3, hEval_rzc4, hEval_rzc5, hEval_rzc6, hEval_rzc7]
lemma hEval_rzg1 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg1 = Irzg1 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc8 + Przc9) + Przc10) + Przc11) + Przc12) + Przc13) + Przc14) + Przc15)) = ((((((((Irzc8 s q t + Irzc9 s q t) + Irzc10 s q t) + Irzc11 s q t) + Irzc12 s q t) + Irzc13 s q t) + Irzc14 s q t) + Irzc15 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc8, hEval_rzc9, hEval_rzc10, hEval_rzc11, hEval_rzc12, hEval_rzc13, hEval_rzc14, hEval_rzc15]
lemma hEval_rzg2 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg2 = Irzg2 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc16 + Przc17) + Przc18) + Przc19) + Przc20) + Przc21) + Przc22) + Przc23)) = ((((((((Irzc16 s q t + Irzc17 s q t) + Irzc18 s q t) + Irzc19 s q t) + Irzc20 s q t) + Irzc21 s q t) + Irzc22 s q t) + Irzc23 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc16, hEval_rzc17, hEval_rzc18, hEval_rzc19, hEval_rzc20, hEval_rzc21, hEval_rzc22, hEval_rzc23]
lemma hEval_rzg3 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg3 = Irzg3 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc24 + Przc25) + Przc26) + Przc27) + Przc28) + Przc29) + Przc30) + Przc31)) = ((((((((Irzc24 s q t + Irzc25 s q t) + Irzc26 s q t) + Irzc27 s q t) + Irzc28 s q t) + Irzc29 s q t) + Irzc30 s q t) + Irzc31 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc24, hEval_rzc25, hEval_rzc26, hEval_rzc27, hEval_rzc28, hEval_rzc29, hEval_rzc30, hEval_rzc31]
lemma hEval_rzg4 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg4 = Irzg4 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc32 + Przc33) + Przc34) + Przc35) + Przc36) + Przc37) + Przc38) + Przc39)) = ((((((((Irzc32 s q t + Irzc33 s q t) + Irzc34 s q t) + Irzc35 s q t) + Irzc36 s q t) + Irzc37 s q t) + Irzc38 s q t) + Irzc39 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc32, hEval_rzc33, hEval_rzc34, hEval_rzc35, hEval_rzc36, hEval_rzc37, hEval_rzc38, hEval_rzc39]
lemma hEval_rzg5 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg5 = Irzg5 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc40 + Przc41) + Przc42) + Przc43) + Przc44) + Przc45) + Przc46) + Przc47)) = ((((((((Irzc40 s q t + Irzc41 s q t) + Irzc42 s q t) + Irzc43 s q t) + Irzc44 s q t) + Irzc45 s q t) + Irzc46 s q t) + Irzc47 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc40, hEval_rzc41, hEval_rzc42, hEval_rzc43, hEval_rzc44, hEval_rzc45, hEval_rzc46, hEval_rzc47]
lemma hEval_rzg6 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg6 = Irzg6 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc48 + Przc49) + Przc50) + Przc51) + Przc52) + Przc53) + Przc54) + Przc55)) = ((((((((Irzc48 s q t + Irzc49 s q t) + Irzc50 s q t) + Irzc51 s q t) + Irzc52 s q t) + Irzc53 s q t) + Irzc54 s q t) + Irzc55 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc48, hEval_rzc49, hEval_rzc50, hEval_rzc51, hEval_rzc52, hEval_rzc53, hEval_rzc54, hEval_rzc55]
lemma hEval_rzg7 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg7 = Irzg7 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc56 + Przc57) + Przc58) + Przc59) + Przc60) + Przc61) + Przc62) + Przc63)) = ((((((((Irzc56 s q t + Irzc57 s q t) + Irzc58 s q t) + Irzc59 s q t) + Irzc60 s q t) + Irzc61 s q t) + Irzc62 s q t) + Irzc63 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc56, hEval_rzc57, hEval_rzc58, hEval_rzc59, hEval_rzc60, hEval_rzc61, hEval_rzc62, hEval_rzc63]
lemma hEval_rzg8 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg8 = Irzg8 s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((Przc64 + Przc65) + Przc66) + Przc67) + Przc68) + Przc69) + Przc70) + Przc71)) = ((((((((Irzc64 s q t + Irzc65 s q t) + Irzc66 s q t) + Irzc67 s q t) + Irzc68 s q t) + Irzc69 s q t) + Irzc70 s q t) + Irzc71 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzc64, hEval_rzc65, hEval_rzc66, hEval_rzc67, hEval_rzc68, hEval_rzc69, hEval_rzc70, hEval_rzc71]
lemma hEval_rzg9 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Przg9 = Irzg9 s q t := by
  show MvPolynomial.eval (v3Int s q t) (Przc72) = (Irzc72 s q t)
  simp only [MvPolynomial.eval_add, hEval_rzc72]
lemma hEval_rz (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) Prz = Irz s q t := by
  show MvPolynomial.eval (v3Int s q t) ((((((((((Przg0 + Przg1) + Przg2) + Przg3) + Przg4) + Przg5) + Przg6) + Przg7) + Przg8) + Przg9)) = ((((((((((Irzg0 s q t + Irzg1 s q t) + Irzg2 s q t) + Irzg3 s q t) + Irzg4 s q t) + Irzg5 s q t) + Irzg6 s q t) + Irzg7 s q t) + Irzg8 s q t) + Irzg9 s q t))
  simp only [MvPolynomial.eval_add, hEval_rzg0, hEval_rzg1, hEval_rzg2, hEval_rzg3, hEval_rzg4, hEval_rzg5, hEval_rzg6, hEval_rzg7, hEval_rzg8, hEval_rzg9]
lemma hEval_V000002 (s q t : ℤ) : MvPolynomial.eval (v3Int s q t) PV000002 = IV000002 s q t := by
  show MvPolynomial.eval (v3Int s q t) (((PLz - (PFz * Pqz)) - Prz)) = (((ILz s q t - (IFz s q t * Iqz s q t)) - Irz s q t))
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_mul, hEval_Lz, hEval_Fz, hEval_qz, hEval_rz]
lemma V000002_hev_qm9 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-9) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm8 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-8) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm7 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-7) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm6 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-6) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm5 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-5) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm4 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-4) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm3 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-3) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm2 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-2) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qm1 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-1) t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

lemma V000002_hev_qp0 : ∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 0 t) PV000002 = 0 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  interval_cases t <;> rw [hEval_V000002] <;> decide

theorem solution :
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-9) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-8) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-7) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-6) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-5) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-4) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-3) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-2) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) (-1) t) PV000002 = 0) ∧
    (∀ t ∈ Finset.Icc (-52) 52, MvPolynomial.eval (v3Int (V000002B : ℤ) 0 t) PV000002 = 0) := by
  exact ⟨V000002_hev_qm9, V000002_hev_qm8, V000002_hev_qm7, V000002_hev_qm6, V000002_hev_qm5, V000002_hev_qm4, V000002_hev_qm3, V000002_hev_qm2, V000002_hev_qm1, V000002_hev_qp0⟩
