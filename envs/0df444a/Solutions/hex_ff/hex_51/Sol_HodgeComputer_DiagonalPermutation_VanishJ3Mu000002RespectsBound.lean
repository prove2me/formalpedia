-- Prove2me | solution 1 for HodgeComputer.DiagonalPermutation.VanishJ3Mu000002RespectsBound
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T03:09:54.419492+00:00
-- url     : https://prove2.me/submissions/e70f5040-c9d4-4ca8-9772-419b850e14e9

import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Theorems.hex_31.hex_c2.Thm_HodgeComputer_Formal_KroneckerCheck_mvPoly3_eq_zero_of_kronecker_grid
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open MvPolynomial PolynomialEncoding.KroneckerCheck

open VanishJ3Mu000002

lemma hCleaf {Qmax Tmax : ℕ} (n : ℤ) :
    RespectsBound Qmax Tmax (MvPolynomial.C n) ⟨0, 0, 0, n.natAbs⟩ := by
  have h := (respectsBoundRel Qmax Tmax).rel_ofInt n
  have hC : (n : P3Z) = MvPolynomial.C n :=
    (map_intCast (MvPolynomial.C : ℤ →+* P3Z) n).symm
  dsimp only [poly3Ops, ringOps, pbOps] at h
  rw [hC] at h
  exact h
lemma hX0leaf {Qmax Tmax : ℕ} :
    RespectsBound Qmax Tmax (MvPolynomial.X 0) ⟨1, 0, 0, 1⟩ :=
  respectsBound_X0 Qmax Tmax
lemma hX1leaf {Qmax Tmax : ℕ} :
    RespectsBound Qmax Tmax (MvPolynomial.X 1) ⟨0, 1, 0, Qmax⟩ :=
  respectsBound_X1 Qmax Tmax
lemma hX2leaf {Qmax Tmax : ℕ} :
    RespectsBound Qmax Tmax (MvPolynomial.X 2) ⟨0, 0, 1, Tmax⟩ :=
  respectsBound_X2 Qmax Tmax
lemma hR_Lzc0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc0 ⟨39, 39, 91, ((((2732730 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 91)) + (((4294290 * (1 ^ 39)) * (Qmax ^ 39)) * (Tmax ^ 66)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7) + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))) ⟨39, 39, 91, ((((2732730 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 91)) + (((4294290 * (1 ^ 39)) * (Qmax ^ 39)) * (Tmax ^ 66)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2732730)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 91 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4294290)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 66 hX2leaf)))
lemma hR_Lzc1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc1 ⟨39, 65, 53, ((((525525 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 53)) + (((825825 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 28)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) ⟨39, 65, 53, ((((525525 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 53)) + (((825825 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 28)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (525525)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 53 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (825825)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 28 hX2leaf)))
lemma hR_Lzc2 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc2 ⟨39, 65, 29, ((((175175 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 29)) + (((275275 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 4)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) ⟨39, 65, 29, ((((175175 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 29)) + (((275275 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 4)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (175175)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 29 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (275275)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 4 hX2leaf)))
lemma hR_Lzc3 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc3 ⟨52, 79, 26, ((((325325 * (1 ^ 39)) * (Qmax ^ 79)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 79)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨52, 79, 26, ((((325325 * (1 ^ 39)) * (Qmax ^ 79)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 79)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (325325)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 79 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (511225)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 79 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_Lzc4 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc4 ⟨52, 3, 79, ((((2732730 * (1 ^ 52)) * (Qmax ^ 3)) * (Tmax ^ 65)) + (((4294290 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 79)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) ⟨52, 3, 79, ((((2732730 * (1 ^ 52)) * (Qmax ^ 3)) * (Tmax ^ 65)) + (((4294290 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 79)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2732730)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 65 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4294290)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 79 hX2leaf)))
lemma hR_Lzc5 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc5 ⟨52, 29, 41, ((((525525 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 27)) + (((825825 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 41)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) ⟨52, 29, 41, ((((525525 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 27)) + (((825825 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 41)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (525525)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (825825)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 41 hX2leaf)))
lemma hR_Lzc6 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc6 ⟨52, 29, 17, ((((175175 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 3)) + (((275275 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) ⟨52, 29, 17, ((((175175 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 3)) + (((275275 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (175175)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 3 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (275275)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 17 hX2leaf)))
lemma hR_Lzc7 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc7 ⟨52, 55, 26, ((((325325 * (1 ^ 39)) * (Qmax ^ 55)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 55)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨52, 55, 26, ((((325325 * (1 ^ 39)) * (Qmax ^ 55)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 55)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (325325)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 55 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (511225)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 55 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_Lzc8 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc8 ⟨65, 43, 14, (((325325 * (1 ^ 65)) * (Qmax ^ 43)) + (((511225 * (1 ^ 39)) * (Qmax ^ 43)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨65, 43, 14, (((325325 * (1 ^ 65)) * (Qmax ^ 43)) + (((511225 * (1 ^ 39)) * (Qmax ^ 43)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (325325)) (R.rel_pow 65 hX0leaf)) (R.rel_pow 43 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (511225)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 43 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_Lzc9 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc9 ⟨65, 19, 14, (((325325 * (1 ^ 65)) * (Qmax ^ 19)) + (((511225 * (1 ^ 39)) * (Qmax ^ 19)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨65, 19, 14, (((325325 * (1 ^ 65)) * (Qmax ^ 19)) + (((511225 * (1 ^ 39)) * (Qmax ^ 19)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (325325)) (R.rel_pow 65 hX0leaf)) (R.rel_pow 19 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (511225)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 19 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_Lzc10 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc10 ⟨66, 0, 104, (((9249240 * (1 ^ 66)) * (Tmax ^ 78)) + ((9249240 * (1 ^ 40)) * (Tmax ^ 104)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 8))) ⟨66, 0, 104, (((9249240 * (1 ^ 66)) * (Tmax ^ 78)) + ((9249240 * (1 ^ 40)) * (Tmax ^ 104)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (9249240)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 78 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (9249240)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 104 hX2leaf)))
lemma hR_Lzc11 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc11 ⟨66, 26, 66, ((((1778700 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 40)) + (((1778700 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 66)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))) ⟨66, 26, 66, ((((1778700 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 40)) + (((1778700 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 66)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1778700)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 40 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1778700)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 66 hX2leaf)))
lemma hR_Lzc12 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc12 ⟨66, 26, 42, ((((592900 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 16)) + (((592900 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 42)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))) ⟨66, 26, 42, ((((592900 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 16)) + (((592900 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 42)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (592900)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 16 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (592900)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 42 hX2leaf)))
lemma hR_Lzc13 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc13 ⟨79, 40, 39, ((((1101100 * (1 ^ 79)) * (Qmax ^ 40)) * (Tmax ^ 13)) + (((1101100 * (1 ^ 53)) * (Qmax ^ 40)) * (Tmax ^ 39)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) ⟨79, 40, 39, ((((1101100 * (1 ^ 79)) * (Qmax ^ 40)) * (Tmax ^ 13)) + (((1101100 * (1 ^ 53)) * (Qmax ^ 40)) * (Tmax ^ 39)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1101100)) (R.rel_pow 79 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1101100)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 39 hX2leaf)))
lemma hR_Lzc14 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc14 ⟨79, 16, 39, ((((1101100 * (1 ^ 79)) * (Qmax ^ 16)) * (Tmax ^ 13)) + (((1101100 * (1 ^ 53)) * (Qmax ^ 16)) * (Tmax ^ 39)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) ⟨79, 16, 39, ((((1101100 * (1 ^ 79)) * (Qmax ^ 16)) * (Tmax ^ 13)) + (((1101100 * (1 ^ 53)) * (Qmax ^ 16)) * (Tmax ^ 39)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1101100)) (R.rel_pow 79 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1101100)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 39 hX2leaf)))
lemma hR_Lzc15 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc15 ⟨41, 13, 91, ((((24594570 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 91)) + (((38648610 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 66)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7) + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))) ⟨41, 13, 91, ((((24594570 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 91)) + (((38648610 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 66)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (24594570)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 91 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (38648610)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 66 hX2leaf)))
lemma hR_Lzc16 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc16 ⟨67, 39, 52, ((((525525 * (1 ^ 67)) * (Qmax ^ 39)) * (Tmax ^ 26)) + (((175175 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 52)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) ⟨67, 39, 52, ((((525525 * (1 ^ 67)) * (Qmax ^ 39)) * (Tmax ^ 26)) + (((175175 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 52)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (525525)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (175175)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 52 hX2leaf)))
lemma hR_Lzc17 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc17 ⟨80, 39, 27, ((((275275 * (1 ^ 80)) * (Qmax ^ 39)) * (Tmax ^ 1)) + (((825825 * (1 ^ 54)) * (Qmax ^ 39)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨80, 39, 27, ((((275275 * (1 ^ 80)) * (Qmax ^ 39)) * (Tmax ^ 1)) + (((825825 * (1 ^ 54)) * (Qmax ^ 39)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-275275)) (R.rel_pow 80 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-825825)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_Lzc18 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc18 ⟨41, 39, 53, ((((4729725 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 53)) + (((7432425 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 28)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) ⟨41, 39, 53, ((((4729725 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 53)) + (((7432425 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 28)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4729725)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 53 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (7432425)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 28 hX2leaf)))
lemma hR_Lzc19 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc19 ⟨41, 39, 29, ((((1576575 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((2477475 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 4)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) ⟨41, 39, 29, ((((1576575 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((2477475 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 4)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1576575)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 29 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2477475)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 4 hX2leaf)))
lemma hR_Lzc20 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc20 ⟨54, 1, 79, ((((24594570 * (1 ^ 54)) * (Qmax ^ 1)) * (Tmax ^ 65)) + (((38648610 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 79)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) ⟨54, 1, 79, ((((24594570 * (1 ^ 54)) * (Qmax ^ 1)) * (Tmax ^ 65)) + (((38648610 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 79)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (24594570)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 65 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (38648610)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 79 hX2leaf)))
lemma hR_Lzc21 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc21 ⟨54, 27, 41, ((((4729725 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 27)) + (((7432425 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 41)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) ⟨54, 27, 41, ((((4729725 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 27)) + (((7432425 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 41)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4729725)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (7432425)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 41 hX2leaf)))
lemma hR_Lzc22 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc22 ⟨54, 27, 17, ((((1576575 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 3)) + (((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 17)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) ⟨54, 27, 17, ((((1576575 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 3)) + (((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 17)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1576575)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 3 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2477475)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 17 hX2leaf)))
lemma hR_Lzc23 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc23 ⟨54, 53, 26, ((((2927925 * (1 ^ 41)) * (Qmax ^ 53)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 53)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨54, 53, 26, ((((2927925 * (1 ^ 41)) * (Qmax ^ 53)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 53)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2927925)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 53 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4601025)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 53 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_Lzc24 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc24 ⟨67, 41, 14, (((2927925 * (1 ^ 67)) * (Qmax ^ 41)) + (((4601025 * (1 ^ 41)) * (Qmax ^ 41)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨67, 41, 14, (((2927925 * (1 ^ 67)) * (Qmax ^ 41)) + (((4601025 * (1 ^ 41)) * (Qmax ^ 41)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (2927925)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 41 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4601025)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 41 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_Lzc25 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc25 ⟨93, 3, 26, (((175175 * (1 ^ 93)) * (Qmax ^ 3)) + (((525525 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 3 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨93, 3, 26, (((175175 * (1 ^ 93)) * (Qmax ^ 3)) + (((525525 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-175175)) (R.rel_pow 93 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-525525)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_Lzc26 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc26 ⟨67, 3, 40, ((((275275 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 14)) + (((275275 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) ⟨67, 3, 40, ((((275275 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 14)) + (((275275 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (275275)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-275275)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 40 hX2leaf)))
lemma hR_Lzc27 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc27 ⟨54, 29, 26, ((((2927925 * (1 ^ 41)) * (Qmax ^ 29)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 29)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨54, 29, 26, ((((2927925 * (1 ^ 41)) * (Qmax ^ 29)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 29)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2927925)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4601025)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_Lzc28 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc28 ⟨67, 17, 14, (((2927925 * (1 ^ 67)) * (Qmax ^ 17)) + (((4601025 * (1 ^ 41)) * (Qmax ^ 17)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨67, 17, 14, (((2927925 * (1 ^ 67)) * (Qmax ^ 17)) + (((4601025 * (1 ^ 41)) * (Qmax ^ 17)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (2927925)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 17 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4601025)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 17 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_Lzc29 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc29 ⟨42, 52, 39, ((((1656200 * (1 ^ 29)) * (Qmax ^ 52)) * (Tmax ^ 39)) + (((2602600 * (1 ^ 42)) * (Qmax ^ 52)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1656200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (2602600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨42, 52, 39, ((((1656200 * (1 ^ 29)) * (Qmax ^ 52)) * (Tmax ^ 39)) + (((2602600 * (1 ^ 42)) * (Qmax ^ 52)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1656200)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 52 hX1leaf)) (R.rel_pow 39 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2602600)) (R.rel_pow 42 hX0leaf)) (R.rel_pow 52 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_Lzc30 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc30 ⟨55, 40, 27, ((((2484300 * (1 ^ 55)) * (Qmax ^ 40)) * (Tmax ^ 13)) + (((3253250 * (1 ^ 29)) * (Qmax ^ 40)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2484300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (3253250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨55, 40, 27, ((((2484300 * (1 ^ 55)) * (Qmax ^ 40)) * (Tmax ^ 13)) + (((3253250 * (1 ^ 29)) * (Qmax ^ 40)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2484300)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (3253250)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_Lzc31 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc31 ⟨55, 40, 13, ((((1022450 * (1 ^ 42)) * (Qmax ^ 40)) * (Tmax ^ 2)) + (((828100 * (1 ^ 55)) * (Qmax ^ 16)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-1022450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-828100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨55, 40, 13, ((((1022450 * (1 ^ 42)) * (Qmax ^ 40)) * (Tmax ^ 2)) + (((828100 * (1 ^ 55)) * (Qmax ^ 16)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-1022450)) (R.rel_pow 42 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 2 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-828100)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_Lzc32 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc32 ⟨42, 16, 27, ((((650650 * (1 ^ 29)) * (Qmax ^ 16)) * (Tmax ^ 27)) + (((3067350 * (1 ^ 42)) * (Qmax ^ 16)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (650650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (3067350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨42, 16, 27, ((((650650 * (1 ^ 29)) * (Qmax ^ 16)) * (Tmax ^ 27)) + (((3067350 * (1 ^ 42)) * (Qmax ^ 16)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (650650)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (3067350)) (R.rel_pow 42 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_Lzc33 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc33 ⟨55, 4, 15, ((((1301300 * (1 ^ 55)) * (Qmax ^ 4)) * (Tmax ^ 1)) + (((2044900 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 15)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1301300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (2044900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) ⟨55, 4, 15, ((((1301300 * (1 ^ 55)) * (Qmax ^ 4)) * (Tmax ^ 1)) + (((2044900 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 15)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1301300)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 4 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2044900)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 4 hX1leaf)) (R.rel_pow 15 hX2leaf)))
lemma hR_Lzc34 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc34 ⟨69, 13, 52, ((((175175 * (1 ^ 69)) * (Qmax ^ 13)) * (Tmax ^ 26)) + (((875875 * (1 ^ 43)) * (Qmax ^ 13)) * (Tmax ^ 52)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (875875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) ⟨69, 13, 52, ((((175175 * (1 ^ 69)) * (Qmax ^ 13)) * (Tmax ^ 26)) + (((875875 * (1 ^ 43)) * (Qmax ^ 13)) * (Tmax ^ 52)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-175175)) (R.rel_pow 69 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (875875)) (R.rel_pow 43 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 52 hX2leaf)))
lemma hR_Lzc35 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc35 ⟨82, 13, 27, ((((825825 * (1 ^ 82)) * (Qmax ^ 13)) * (Tmax ^ 1)) + (((2477475 * (1 ^ 56)) * (Qmax ^ 13)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨82, 13, 27, ((((825825 * (1 ^ 82)) * (Qmax ^ 13)) * (Tmax ^ 1)) + (((2477475 * (1 ^ 56)) * (Qmax ^ 13)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (825825)) (R.rel_pow 82 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2477475)) (R.rel_pow 56 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_Lzc36 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc36 ⟨95, 1, 26, (((525525 * (1 ^ 95)) * (Qmax ^ 1)) + (((1576575 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 1 + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨95, 1, 26, (((525525 * (1 ^ 95)) * (Qmax ^ 1)) + (((1576575 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (525525)) (R.rel_pow 95 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1576575)) (R.rel_pow 69 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_Lzc37 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc37 ⟨69, 1, 40, ((((275275 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 14)) + (((1926925 * (1 ^ 43)) * (Qmax ^ 1)) * (Tmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1926925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) ⟨69, 1, 40, ((((275275 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 14)) + (((1926925 * (1 ^ 43)) * (Qmax ^ 1)) * (Tmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (275275)) (R.rel_pow 69 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1926925)) (R.rel_pow 43 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 40 hX2leaf)))
lemma hR_Lzc38 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc38 ⟨31, 26, 65, (((216432216 * (1 ^ 31)) * (Tmax ^ 65)) + (((41621580 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨31, 26, 65, (((216432216 * (1 ^ 31)) * (Tmax ^ 65)) + (((41621580 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (216432216)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 65 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (41621580)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_Lzc39 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc39 ⟨44, 40, 3, ((((13873860 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 3)) + ((25765740 * (1 ^ 44)) * (Qmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3))) ⟨44, 40, 3, ((((13873860 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 3)) + ((25765740 * (1 ^ 44)) * (Qmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (13873860)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 3 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (25765740)) (R.rel_pow 44 hX0leaf)) (R.rel_pow 40 hX1leaf)))
lemma hR_Lzc40 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc40 ⟨44, 39, 13, (((25765740 * (1 ^ 44)) * (Qmax ^ 16)) + (((27327300 * (1 ^ 32)) * (Qmax ^ 39)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨44, 39, 13, (((25765740 * (1 ^ 44)) * (Qmax ^ 16)) + (((27327300 * (1 ^ 32)) * (Qmax ^ 39)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (25765740)) (R.rel_pow 44 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (27327300)) (R.rel_pow 32 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_Lzc41 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc41 ⟨72, 3, 1, ((((21471450 * (1 ^ 32)) * (Qmax ^ 3)) * (Tmax ^ 1)) + (9249240 * (1 ^ 72)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (7 + 13 * 5))) ⟨72, 3, 1, ((((21471450 * (1 ^ 32)) * (Qmax ^ 3)) * (Tmax ^ 1)) + (9249240 * (1 ^ 72)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (21471450)) (R.rel_pow 32 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (hCleaf (9249240)) (R.rel_pow 72 hX0leaf)))
lemma hR_Lzc42 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc42 ⟨46, 13, 26, (((27747720 * (1 ^ 46)) * (Tmax ^ 26)) + (((16396380 * (1 ^ 34)) * (Qmax ^ 13)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (7 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (8 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨46, 13, 26, (((27747720 * (1 ^ 46)) * (Tmax ^ 26)) + (((16396380 * (1 ^ 34)) * (Qmax ^ 13)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (27747720)) (R.rel_pow 46 hX0leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (16396380)) (R.rel_pow 34 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_Lzc43 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzc43 ⟨34, 1, 1, (((12882870 * (1 ^ 34)) * (Qmax ^ 1)) * (Tmax ^ 1))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax (MvPolynomial.C (12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (8 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1) ⟨34, 1, 1, (((12882870 * (1 ^ 34)) * (Qmax ^ 1)) * (Tmax ^ 1))⟩
  exact (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (12882870)) (R.rel_pow 34 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 1 hX2leaf))
lemma hR_Lzg0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzg0 ⟨52, 79, 91, MLzg0 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((PLzc0 + PLzc1) + PLzc2) + PLzc3) + PLzc4) + PLzc5) + PLzc6) + PLzc7)) ⟨52, 79, 91, MLzg0 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Lzc0) (hR_Lzc1)) (hR_Lzc2)) (hR_Lzc3)) (hR_Lzc4)) (hR_Lzc5)) (hR_Lzc6)) (hR_Lzc7))
lemma hR_Lzg1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzg1 ⟨79, 43, 104, MLzg1 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((PLzc8 + PLzc9) + PLzc10) + PLzc11) + PLzc12) + PLzc13) + PLzc14) + PLzc15)) ⟨79, 43, 104, MLzg1 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Lzc8) (hR_Lzc9)) (hR_Lzc10)) (hR_Lzc11)) (hR_Lzc12)) (hR_Lzc13)) (hR_Lzc14)) (hR_Lzc15))
lemma hR_Lzg2 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzg2 ⟨80, 53, 79, MLzg2 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((PLzc16 + PLzc17) + PLzc18) + PLzc19) + PLzc20) + PLzc21) + PLzc22) + PLzc23)) ⟨80, 53, 79, MLzg2 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Lzc16) (hR_Lzc17)) (hR_Lzc18)) (hR_Lzc19)) (hR_Lzc20)) (hR_Lzc21)) (hR_Lzc22)) (hR_Lzc23))
lemma hR_Lzg3 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzg3 ⟨93, 52, 40, MLzg3 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((PLzc24 + PLzc25) + PLzc26) + PLzc27) + PLzc28) + PLzc29) + PLzc30) + PLzc31)) ⟨93, 52, 40, MLzg3 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Lzc24) (hR_Lzc25)) (hR_Lzc26)) (hR_Lzc27)) (hR_Lzc28)) (hR_Lzc29)) (hR_Lzc30)) (hR_Lzc31))
lemma hR_Lzg4 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzg4 ⟨95, 40, 65, MLzg4 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((PLzc32 + PLzc33) + PLzc34) + PLzc35) + PLzc36) + PLzc37) + PLzc38) + PLzc39)) ⟨95, 40, 65, MLzg4 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Lzc32) (hR_Lzc33)) (hR_Lzc34)) (hR_Lzc35)) (hR_Lzc36)) (hR_Lzc37)) (hR_Lzc38)) (hR_Lzc39))
lemma hR_Lzg5 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLzg5 ⟨72, 39, 26, MLzg5 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((PLzc40 + PLzc41) + PLzc42) + PLzc43)) ⟨72, 39, 26, MLzg5 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (hR_Lzc40) (hR_Lzc41)) (hR_Lzc42)) (hR_Lzc43))
lemma hR_Lz {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PLz ⟨95, 79, 104, MLz Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((PLzg0 + PLzg1) + PLzg2) + PLzg3) + PLzg4) + PLzg5)) ⟨95, 79, 104, MLz Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Lzg0) (hR_Lzg1)) (hR_Lzg2)) (hR_Lzg3)) (hR_Lzg4)) (hR_Lzg5))
lemma hR_Fzc0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc0 ⟨78, 0, 78, ((1001 * (1 ^ 78)) + (1001 * (Tmax ^ 78)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6))) ⟨78, 0, 78, ((1001 * (1 ^ 78)) + (1001 * (Tmax ^ 78)))⟩
  exact (R.rel_add (R.rel_mul (hCleaf (1001)) (R.rel_pow 78 hX0leaf)) (R.rel_mul (hCleaf (1001)) (R.rel_pow 78 hX2leaf)))
lemma hR_Fzc1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc1 ⟨0, 26, 40, ((1001 * (Tmax ^ 6)) + ((385 * (Qmax ^ 26)) * (Tmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) ⟨0, 26, 40, ((1001 * (Tmax ^ 6)) + ((385 * (Qmax ^ 26)) * (Tmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (hCleaf (1001)) (R.rel_pow 6 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (385)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 40 hX2leaf)))
lemma hR_Fzc2 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc2 ⟨0, 78, 16, (((385 * (Qmax ^ 26)) * (Tmax ^ 16)) + (1001 * (Qmax ^ 78)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))) ⟨0, 78, 16, (((385 * (Qmax ^ 26)) * (Tmax ^ 16)) + (1001 * (Qmax ^ 78)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (385)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 16 hX2leaf)) (R.rel_mul (hCleaf (1001)) (R.rel_pow 78 hX1leaf)))
lemma hR_Fzc3 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc3 ⟨13, 40, 13, ((((715 * (1 ^ 13)) * (Qmax ^ 40)) * (Tmax ^ 13)) + ((455 * (Qmax ^ 40)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨13, 40, 13, ((((715 * (1 ^ 13)) * (Qmax ^ 40)) * (Tmax ^ 13)) + ((455 * (Qmax ^ 40)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (715)) (R.rel_pow 13 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (455)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_Fzc4 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc4 ⟨39, 2, 3, ((((385 * (1 ^ 39)) * (Qmax ^ 2)) * (Tmax ^ 1)) + (((385 * (1 ^ 13)) * (Qmax ^ 2)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨39, 2, 3, ((((385 * (1 ^ 39)) * (Qmax ^ 2)) * (Tmax ^ 1)) + (((385 * (1 ^ 13)) * (Qmax ^ 2)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (385)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (385)) (R.rel_pow 13 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_Fzc5 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc5 ⟨13, 16, 13, ((((715 * (1 ^ 13)) * (Qmax ^ 16)) * (Tmax ^ 13)) + ((455 * (Qmax ^ 16)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨13, 16, 13, ((((715 * (1 ^ 13)) * (Qmax ^ 16)) * (Tmax ^ 13)) + ((455 * (Qmax ^ 16)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (715)) (R.rel_pow 13 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (455)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_Fzc6 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc6 ⟨1, 39, 26, ((1001 * (Qmax ^ 6)) + (((455 * (1 ^ 1)) * (Qmax ^ 39)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨1, 39, 26, ((1001 * (Qmax ^ 6)) + (((455 * (1 ^ 1)) * (Qmax ^ 39)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (hCleaf (1001)) (R.rel_pow 6 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (455)) (R.rel_pow 1 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_Fzc7 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc7 ⟨27, 39, 1, ((((715 * (1 ^ 14)) * (Qmax ^ 39)) * (Tmax ^ 1)) + ((455 * (1 ^ 27)) * (Qmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3)) ⟨27, 39, 1, ((((715 * (1 ^ 14)) * (Qmax ^ 39)) * (Tmax ^ 1)) + ((455 * (1 ^ 27)) * (Qmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (715)) (R.rel_pow 14 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (455)) (R.rel_pow 27 hX0leaf)) (R.rel_pow 3 hX1leaf)))
lemma hR_Fzc8 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc8 ⟨41, 3, 14, ((((715 * (1 ^ 1)) * (Qmax ^ 3)) * (Tmax ^ 14)) + ((385 * (1 ^ 41)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨41, 3, 14, ((((715 * (1 ^ 1)) * (Qmax ^ 3)) * (Tmax ^ 14)) + ((385 * (1 ^ 41)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (715)) (R.rel_pow 1 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (385)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_Fzc9 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc9 ⟨15, 13, 39, (((385 * (1 ^ 15)) * (Tmax ^ 39)) + (((455 * (1 ^ 3)) * (Qmax ^ 13)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨15, 13, 39, (((385 * (1 ^ 15)) * (Tmax ^ 39)) + (((455 * (1 ^ 3)) * (Qmax ^ 13)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (385)) (R.rel_pow 15 hX0leaf)) (R.rel_pow 39 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (455)) (R.rel_pow 3 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_Fzc10 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc10 ⟨29, 13, 1, ((((715 * (1 ^ 16)) * (Qmax ^ 13)) * (Tmax ^ 1)) + ((455 * (1 ^ 29)) * (Qmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1)) ⟨29, 13, 1, ((((715 * (1 ^ 16)) * (Qmax ^ 13)) * (Tmax ^ 1)) + ((455 * (1 ^ 29)) * (Qmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (715)) (R.rel_pow 16 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (455)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 1 hX1leaf)))
lemma hR_Fzc11 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzc11 ⟨6, 1, 14, ((((715 * (1 ^ 3)) * (Qmax ^ 1)) * (Tmax ^ 14)) + (1001 * (1 ^ 6)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6)) ⟨6, 1, 14, ((((715 * (1 ^ 3)) * (Qmax ^ 1)) * (Tmax ^ 14)) + (1001 * (1 ^ 6)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (715)) (R.rel_pow 3 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (hCleaf (1001)) (R.rel_pow 6 hX0leaf)))
lemma hR_Fzg0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzg0 ⟨78, 78, 78, MFzg0 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((PFzc0 + PFzc1) + PFzc2) + PFzc3) + PFzc4) + PFzc5) + PFzc6) + PFzc7)) ⟨78, 78, 78, MFzg0 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_Fzc0) (hR_Fzc1)) (hR_Fzc2)) (hR_Fzc3)) (hR_Fzc4)) (hR_Fzc5)) (hR_Fzc6)) (hR_Fzc7))
lemma hR_Fzg1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFzg1 ⟨41, 13, 39, MFzg1 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((PFzc8 + PFzc9) + PFzc10) + PFzc11)) ⟨41, 13, 39, MFzg1 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (hR_Fzc8) (hR_Fzc9)) (hR_Fzc10)) (hR_Fzc11))
lemma hR_Fz {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PFz ⟨78, 78, 78, MFz Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((PFzg0 + PFzg1)) ⟨78, 78, 78, MFz Qmax Tmax⟩
  exact (R.rel_add (hR_Fzg0) (hR_Fzg1))
lemma hR_qzc0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Pqzc0 ⟨26, 39, 13, ((((27300 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 13)) + (((21450 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (27300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (21450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨26, 39, 13, ((((27300 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 13)) + (((21450 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (27300)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (21450)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_qzc1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Pqzc1 ⟨66, 0, 26, ((9240 * (1 ^ 66)) + ((27720 * (1 ^ 40)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (9240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (27720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨66, 0, 26, ((9240 * (1 ^ 66)) + ((27720 * (1 ^ 40)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (hCleaf (9240)) (R.rel_pow 66 hX0leaf)) (R.rel_mul (R.rel_mul (hCleaf (27720)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_qzc2 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Pqzc2 ⟨28, 13, 13, ((((16380 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 13)) + (((12870 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (16380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (12870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨28, 13, 13, ((((16380 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 13)) + (((12870 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (16380)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (12870)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_qzg0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Pqzg0 ⟨66, 39, 26, Mqzg0 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax (((Pqzc0 + Pqzc1) + Pqzc2)) ⟨66, 39, 26, Mqzg0 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (hR_qzc0) (hR_qzc1)) (hR_qzc2))
lemma hR_qz {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Pqz ⟨66, 39, 26, Mqz Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax (Pqzg0) ⟨66, 39, 26, Mqz Qmax Tmax⟩
  exact (hR_qzg0)
lemma hR_rzc0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc0 ⟨104, 39, 91, ((((27327300 * (1 ^ 104)) * (Qmax ^ 39)) * (Tmax ^ 13)) + (((24594570 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 91)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7))) ⟨104, 39, 91, ((((27327300 * (1 ^ 104)) * (Qmax ^ 39)) * (Tmax ^ 13)) + (((24594570 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 91)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-27327300)) (R.rel_pow 104 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-24594570)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 91 hX2leaf)))
lemma hR_rzc1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc1 ⟨39, 39, 66, ((((4294290 * (1 ^ 39)) * (Qmax ^ 39)) * (Tmax ^ 66)) + (((27327300 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 19)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))) ⟨39, 39, 66, ((((4294290 * (1 ^ 39)) * (Qmax ^ 39)) * (Tmax ^ 66)) + (((27327300 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 19)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4294290)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 66 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-27327300)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 19 hX2leaf)))
lemma hR_rzc2 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc2 ⟨39, 65, 53, ((((9984975 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 53)) + (((825825 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 28)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-9984975 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) ⟨39, 65, 53, ((((9984975 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 53)) + (((825825 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 28)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9984975)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 53 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (825825)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 28 hX2leaf)))
lemma hR_rzc3 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc3 ⟨39, 65, 29, ((((10335325 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 29)) + (((275275 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 4)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-10335325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) ⟨39, 65, 29, ((((10335325 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 29)) + (((275275 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 4)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10335325)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 29 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (275275)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 65 hX1leaf)) (R.rel_pow 4 hX2leaf)))
lemma hR_rzc4 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc4 ⟨39, 117, 26, ((((27327300 * (1 ^ 26)) * (Qmax ^ 117)) * (Tmax ^ 13)) + (((19194175 * (1 ^ 39)) * (Qmax ^ 79)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 9) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨39, 117, 26, ((((27327300 * (1 ^ 26)) * (Qmax ^ 117)) * (Tmax ^ 13)) + (((19194175 * (1 ^ 39)) * (Qmax ^ 79)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-27327300)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 117 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-19194175)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 79 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_rzc5 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc5 ⟨52, 79, 15, ((((511225 * (1 ^ 52)) * (Qmax ^ 79)) * (Tmax ^ 1)) + (((12421500 * (1 ^ 26)) * (Qmax ^ 79)) * (Tmax ^ 15)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) ⟨52, 79, 15, ((((511225 * (1 ^ 52)) * (Qmax ^ 79)) * (Tmax ^ 1)) + (((12421500 * (1 ^ 26)) * (Qmax ^ 79)) * (Tmax ^ 15)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (511225)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 79 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12421500)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 79 hX1leaf)) (R.rel_pow 15 hX2leaf)))
lemma hR_rzc6 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc6 ⟨65, 41, 16, ((((10510500 * (1 ^ 65)) * (Qmax ^ 41)) * (Tmax ^ 14)) + (((10510500 * (1 ^ 39)) * (Qmax ^ 41)) * (Tmax ^ 16)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))) ⟨65, 41, 16, ((((10510500 * (1 ^ 65)) * (Qmax ^ 41)) * (Tmax ^ 14)) + (((10510500 * (1 ^ 39)) * (Qmax ^ 41)) * (Tmax ^ 16)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10510500)) (R.rel_pow 65 hX0leaf)) (R.rel_pow 41 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10510500)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 41 hX1leaf)) (R.rel_pow 16 hX2leaf)))
lemma hR_rzc7 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc7 ⟨104, 3, 65, ((((2732730 * (1 ^ 52)) * (Qmax ^ 3)) * (Tmax ^ 65)) + (((21471450 * (1 ^ 104)) * (Qmax ^ 3)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨104, 3, 65, ((((2732730 * (1 ^ 52)) * (Qmax ^ 3)) * (Tmax ^ 65)) + (((21471450 * (1 ^ 104)) * (Qmax ^ 3)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2732730)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 65 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-21471450)) (R.rel_pow 104 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc8 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc8 ⟨26, 3, 79, ((((17177160 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 79)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 7)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-17177160 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 7)) ⟨26, 3, 79, ((((17177160 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 79)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 7)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-17177160)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 79 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-21471450)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 7 hX2leaf)))
lemma hR_rzc9 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc9 ⟨52, 29, 41, ((((525525 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 27)) + (((7432425 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 41)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))) ⟨52, 29, 41, ((((525525 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 27)) + (((7432425 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 41)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (525525)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-7432425)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 41 hX2leaf)))
lemma hR_rzc10 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc10 ⟨52, 29, 17, ((((175175 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 3)) + (((7982975 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-7982975 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))) ⟨52, 29, 17, ((((175175 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 3)) + (((7982975 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (175175)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 3 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-7982975)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 17 hX2leaf)))
lemma hR_rzc11 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc11 ⟨52, 55, 26, ((((19194175 * (1 ^ 39)) * (Qmax ^ 55)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 55)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨52, 55, 26, ((((19194175 * (1 ^ 39)) * (Qmax ^ 55)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 55)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-19194175)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 55 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (511225)) (R.rel_pow 52 hX0leaf)) (R.rel_pow 55 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc12 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc12 ⟨26, 81, 15, ((((12421500 * (1 ^ 26)) * (Qmax ^ 55)) * (Tmax ^ 15)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 81)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨26, 81, 15, ((((12421500 * (1 ^ 26)) * (Qmax ^ 55)) * (Tmax ^ 15)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 81)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12421500)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 55 hX1leaf)) (R.rel_pow 15 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-21471450)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 81 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc13 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc13 ⟨65, 43, 14, (((325325 * (1 ^ 65)) * (Qmax ^ 43)) + (((14825525 * (1 ^ 39)) * (Qmax ^ 43)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨65, 43, 14, (((325325 * (1 ^ 65)) * (Qmax ^ 43)) + (((14825525 * (1 ^ 39)) * (Qmax ^ 43)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (325325)) (R.rel_pow 65 hX0leaf)) (R.rel_pow 43 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-14825525)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 43 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_rzc14 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc14 ⟨65, 43, 3, ((((9759750 * (1 ^ 26)) * (Qmax ^ 43)) * (Tmax ^ 3)) + (((8258250 * (1 ^ 65)) * (Qmax ^ 5)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨65, 43, 3, ((((9759750 * (1 ^ 26)) * (Qmax ^ 43)) * (Tmax ^ 3)) + (((8258250 * (1 ^ 65)) * (Qmax ^ 5)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9759750)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 43 hX1leaf)) (R.rel_pow 3 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-8258250)) (R.rel_pow 65 hX0leaf)) (R.rel_pow 5 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_rzc15 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc15 ⟨65, 19, 4, ((((8258250 * (1 ^ 39)) * (Qmax ^ 5)) * (Tmax ^ 4)) + ((325325 * (1 ^ 65)) * (Qmax ^ 19)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1))) ⟨65, 19, 4, ((((8258250 * (1 ^ 39)) * (Qmax ^ 5)) * (Tmax ^ 4)) + ((325325 * (1 ^ 65)) * (Qmax ^ 19)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-8258250)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 5 hX1leaf)) (R.rel_pow 4 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (325325)) (R.rel_pow 65 hX0leaf)) (R.rel_pow 19 hX1leaf)))
lemma hR_rzc16 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc16 ⟨39, 19, 14, ((((14825525 * (1 ^ 39)) * (Qmax ^ 19)) * (Tmax ^ 14)) + (((9759750 * (1 ^ 26)) * (Qmax ^ 19)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨39, 19, 14, ((((14825525 * (1 ^ 39)) * (Qmax ^ 19)) * (Tmax ^ 14)) + (((9759750 * (1 ^ 26)) * (Qmax ^ 19)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-14825525)) (R.rel_pow 39 hX0leaf)) (R.rel_pow 19 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9759750)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 19 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_rzc17 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc17 ⟨26, 45, 13, ((((27327300 * (1 ^ 26)) * (Qmax ^ 45)) * (Tmax ^ 13)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 9)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨26, 45, 13, ((((27327300 * (1 ^ 26)) * (Qmax ^ 45)) * (Tmax ^ 13)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 9)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-27327300)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 45 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-21471450)) (R.rel_pow 26 hX0leaf)) (R.rel_pow 9 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc18 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc18 ⟨144, 0, 26, ((9249240 * (1 ^ 144)) + ((27747720 * (1 ^ 118)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 11) + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 9) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨144, 0, 26, ((9249240 * (1 ^ 144)) + ((27747720 * (1 ^ 118)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (hCleaf (-9249240)) (R.rel_pow 144 hX0leaf)) (R.rel_mul (R.rel_mul (hCleaf (-27747720)) (R.rel_pow 118 hX0leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_rzc19 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc19 ⟨66, 0, 104, (((18498480 * (1 ^ 40)) * (Tmax ^ 104)) + ((9249240 * (1 ^ 66)) * (Tmax ^ 6)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-18498480 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 8) + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 6)) ⟨66, 0, 104, (((18498480 * (1 ^ 40)) * (Tmax ^ 104)) + ((9249240 * (1 ^ 66)) * (Tmax ^ 6)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-18498480)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 104 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (-9249240)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 6 hX2leaf)))
lemma hR_rzc20 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc20 ⟨66, 26, 40, (((27747720 * (1 ^ 40)) * (Tmax ^ 32)) + (((1778700 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 2) + MvPolynomial.C (-1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) ⟨66, 26, 40, (((27747720 * (1 ^ 40)) * (Tmax ^ 32)) + (((1778700 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-27747720)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 32 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-1778700)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 40 hX2leaf)))
lemma hR_rzc21 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc21 ⟨66, 26, 66, ((((8893500 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 66)) + (((2964500 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 16)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-8893500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-2964500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))) ⟨66, 26, 66, ((((8893500 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 66)) + (((2964500 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 16)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-8893500)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 66 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-2964500)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 16 hX2leaf)))
lemma hR_rzc22 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc22 ⟨66, 78, 42, ((((10079300 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 42)) + ((9249240 * (1 ^ 66)) * (Qmax ^ 78)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-10079300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))) ⟨66, 78, 42, ((((10079300 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 42)) + ((9249240 * (1 ^ 66)) * (Qmax ^ 78)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10079300)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 42 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (-9249240)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 78 hX1leaf)))
lemma hR_rzc23 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc23 ⟨40, 78, 39, ((((27747720 * (1 ^ 40)) * (Qmax ^ 78)) * (Tmax ^ 26)) + (((12421500 * (1 ^ 27)) * (Qmax ^ 78)) * (Tmax ^ 39)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) ⟨40, 78, 39, ((((27747720 * (1 ^ 40)) * (Qmax ^ 78)) * (Tmax ^ 26)) + (((12421500 * (1 ^ 27)) * (Qmax ^ 78)) * (Tmax ^ 39)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-27747720)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 78 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12421500)) (R.rel_pow 27 hX0leaf)) (R.rel_pow 78 hX1leaf)) (R.rel_pow 39 hX2leaf)))
lemma hR_rzc24 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc24 ⟨79, 78, 14, ((((19519500 * (1 ^ 40)) * (Qmax ^ 78)) * (Tmax ^ 14)) + (((5505500 * (1 ^ 79)) * (Qmax ^ 40)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-19519500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨79, 78, 14, ((((19519500 * (1 ^ 40)) * (Qmax ^ 78)) * (Tmax ^ 14)) + (((5505500 * (1 ^ 79)) * (Qmax ^ 40)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-19519500)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 78 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-5505500)) (R.rel_pow 79 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_rzc25 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc25 ⟨66, 40, 39, ((((18718700 * (1 ^ 53)) * (Qmax ^ 40)) * (Tmax ^ 39)) + (((4204200 * (1 ^ 66)) * (Qmax ^ 40)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨66, 40, 39, ((((18718700 * (1 ^ 53)) * (Qmax ^ 40)) * (Tmax ^ 39)) + (((4204200 * (1 ^ 66)) * (Qmax ^ 40)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-18718700)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 39 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4204200)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_rzc26 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc26 ⟨105, 40, 28, ((((12612600 * (1 ^ 40)) * (Qmax ^ 40)) * (Tmax ^ 28)) + (((3557400 * (1 ^ 105)) * (Qmax ^ 2)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2) + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨105, 40, 28, ((((12612600 * (1 ^ 40)) * (Qmax ^ 40)) * (Tmax ^ 28)) + (((3557400 * (1 ^ 105)) * (Qmax ^ 2)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12612600)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 28 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-3557400)) (R.rel_pow 105 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc27 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc27 ⟨79, 2, 27, ((((10672200 * (1 ^ 79)) * (Qmax ^ 2)) * (Tmax ^ 27)) + (((3557400 * (1 ^ 79)) * (Qmax ^ 2)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨79, 2, 27, ((((10672200 * (1 ^ 79)) * (Qmax ^ 2)) * (Tmax ^ 27)) + (((3557400 * (1 ^ 79)) * (Qmax ^ 2)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10672200)) (R.rel_pow 79 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-3557400)) (R.rel_pow 79 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_rzc28 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc28 ⟨79, 16, 29, ((((10672200 * (1 ^ 53)) * (Qmax ^ 2)) * (Tmax ^ 29)) + (((5505500 * (1 ^ 79)) * (Qmax ^ 16)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨79, 16, 29, ((((10672200 * (1 ^ 53)) * (Qmax ^ 2)) * (Tmax ^ 29)) + (((5505500 * (1 ^ 79)) * (Qmax ^ 16)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10672200)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 29 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-5505500)) (R.rel_pow 79 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_rzc29 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc29 ⟨66, 16, 39, ((((18718700 * (1 ^ 53)) * (Qmax ^ 16)) * (Tmax ^ 39)) + (((4204200 * (1 ^ 66)) * (Qmax ^ 16)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨66, 16, 39, ((((18718700 * (1 ^ 53)) * (Qmax ^ 16)) * (Tmax ^ 39)) + (((4204200 * (1 ^ 66)) * (Qmax ^ 16)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-18718700)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 39 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4204200)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_rzc30 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc30 ⟨53, 42, 28, ((((12612600 * (1 ^ 40)) * (Qmax ^ 16)) * (Tmax ^ 28)) + (((12421500 * (1 ^ 53)) * (Qmax ^ 42)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2) + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨53, 42, 28, ((((12612600 * (1 ^ 40)) * (Qmax ^ 16)) * (Tmax ^ 28)) + (((12421500 * (1 ^ 53)) * (Qmax ^ 42)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12612600)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 28 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12421500)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 42 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_rzc31 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc31 ⟨40, 42, 27, ((((29279250 * (1 ^ 27)) * (Qmax ^ 42)) * (Tmax ^ 27)) + (((15336750 * (1 ^ 40)) * (Qmax ^ 42)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-29279250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨40, 42, 27, ((((29279250 * (1 ^ 27)) * (Qmax ^ 42)) * (Tmax ^ 27)) + (((15336750 * (1 ^ 40)) * (Qmax ^ 42)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-29279250)) (R.rel_pow 27 hX0leaf)) (R.rel_pow 42 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-15336750)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 42 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_rzc32 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc32 ⟨66, 6, 26, (((9249240 * (1 ^ 66)) * (Qmax ^ 6)) + (((27747720 * (1 ^ 40)) * (Qmax ^ 6)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨66, 6, 26, (((9249240 * (1 ^ 66)) * (Qmax ^ 6)) + (((27747720 * (1 ^ 40)) * (Qmax ^ 6)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-9249240)) (R.rel_pow 66 hX0leaf)) (R.rel_pow 6 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-27747720)) (R.rel_pow 40 hX0leaf)) (R.rel_pow 6 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_rzc33 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc33 ⟨53, 6, 15, ((((9759750 * (1 ^ 53)) * (Qmax ^ 6)) * (Tmax ^ 1)) + (((15336750 * (1 ^ 27)) * (Qmax ^ 6)) * (Tmax ^ 15)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) ⟨53, 6, 15, ((((9759750 * (1 ^ 53)) * (Qmax ^ 6)) * (Tmax ^ 1)) + (((15336750 * (1 ^ 27)) * (Qmax ^ 6)) * (Tmax ^ 15)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9759750)) (R.rel_pow 53 hX0leaf)) (R.rel_pow 6 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-15336750)) (R.rel_pow 27 hX0leaf)) (R.rel_pow 6 hX1leaf)) (R.rel_pow 15 hX2leaf)))
lemma hR_rzc34 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc34 ⟨106, 13, 91, ((((16396380 * (1 ^ 106)) * (Qmax ^ 13)) * (Tmax ^ 13)) + (((8198190 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 91)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (8198190 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7))) ⟨106, 13, 91, ((((16396380 * (1 ^ 106)) * (Qmax ^ 13)) * (Tmax ^ 13)) + (((8198190 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 91)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-16396380)) (R.rel_pow 106 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (8198190)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 91 hX2leaf)))
lemma hR_rzc35 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc35 ⟨41, 13, 66, ((((38648610 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 66)) + (((16396380 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 19)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))) ⟨41, 13, 66, ((((38648610 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 66)) + (((16396380 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 19)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (38648610)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 66 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-16396380)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 19 hX2leaf)))
lemma hR_rzc36 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc36 ⟨67, 39, 52, ((((14189175 * (1 ^ 67)) * (Qmax ^ 39)) * (Tmax ^ 26)) + (((22947925 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 52)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-14189175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-22947925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))) ⟨67, 39, 52, ((((14189175 * (1 ^ 67)) * (Qmax ^ 39)) * (Tmax ^ 26)) + (((22947925 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 52)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-14189175)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-22947925)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 52 hX2leaf)))
lemma hR_rzc37 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc37 ⟨80, 39, 27, ((((6881875 * (1 ^ 80)) * (Qmax ^ 39)) * (Tmax ^ 1)) + (((20645625 * (1 ^ 54)) * (Qmax ^ 39)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-6881875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-20645625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨80, 39, 27, ((((6881875 * (1 ^ 80)) * (Qmax ^ 39)) * (Tmax ^ 1)) + (((20645625 * (1 ^ 54)) * (Qmax ^ 39)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-6881875)) (R.rel_pow 80 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-20645625)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_rzc38 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc38 ⟨41, 39, 53, ((((1576575 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 53)) + (((7432425 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 28)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))) ⟨41, 39, 53, ((((1576575 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 53)) + (((7432425 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 28)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-1576575)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 53 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (7432425)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 28 hX2leaf)))
lemma hR_rzc39 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc39 ⟨41, 39, 29, ((((4729725 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((2477475 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 4)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)) ⟨41, 39, 29, ((((4729725 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((2477475 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 4)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4729725)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 29 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2477475)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 39 hX1leaf)) (R.rel_pow 4 hX2leaf)))
lemma hR_rzc40 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc40 ⟨54, 91, 65, ((((16396380 * (1 ^ 28)) * (Qmax ^ 91)) * (Tmax ^ 13)) + (((24594570 * (1 ^ 54)) * (Qmax ^ 1)) * (Tmax ^ 65)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))) ⟨54, 91, 65, ((((16396380 * (1 ^ 28)) * (Qmax ^ 91)) * (Tmax ^ 13)) + (((24594570 * (1 ^ 54)) * (Qmax ^ 1)) * (Tmax ^ 65)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-16396380)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 91 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (24594570)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 65 hX2leaf)))
lemma hR_rzc41 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc41 ⟨106, 1, 79, ((((12882870 * (1 ^ 106)) * (Qmax ^ 1)) * (Tmax ^ 1)) + (((25765740 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 79)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))) ⟨106, 1, 79, ((((12882870 * (1 ^ 106)) * (Qmax ^ 1)) * (Tmax ^ 1)) + (((25765740 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 79)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12882870)) (R.rel_pow 106 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (25765740)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 79 hX2leaf)))
lemma hR_rzc42 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc42 ⟨54, 27, 27, ((((12882870 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 7)) + (((4729725 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 7 + MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨54, 27, 27, ((((12882870 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 7)) + (((4729725 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12882870)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 7 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4729725)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_rzc43 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc43 ⟨54, 27, 41, ((((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 41)) + (((1576575 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3) + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨54, 27, 41, ((((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 41)) + (((1576575 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (2477475)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 41 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (1576575)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_rzc44 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc44 ⟨41, 53, 26, ((((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 17)) + (((8783775 * (1 ^ 41)) * (Qmax ^ 53)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨41, 53, 26, ((((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 17)) + (((8783775 * (1 ^ 41)) * (Qmax ^ 53)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-2477475)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 27 hX1leaf)) (R.rel_pow 17 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-8783775)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 53 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_rzc45 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc45 ⟨54, 53, 15, ((((4601025 * (1 ^ 54)) * (Qmax ^ 53)) * (Tmax ^ 1)) + (((7452900 * (1 ^ 28)) * (Qmax ^ 53)) * (Tmax ^ 15)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) ⟨54, 53, 15, ((((4601025 * (1 ^ 54)) * (Qmax ^ 53)) * (Tmax ^ 1)) + (((7452900 * (1 ^ 28)) * (Qmax ^ 53)) * (Tmax ^ 15)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4601025)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 53 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-7452900)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 53 hX1leaf)) (R.rel_pow 15 hX2leaf)))
lemma hR_rzc46 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc46 ⟨67, 79, 14, ((((12882870 * (1 ^ 28)) * (Qmax ^ 79)) * (Tmax ^ 1)) + (((6306300 * (1 ^ 67)) * (Qmax ^ 15)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨67, 79, 14, ((((12882870 * (1 ^ 28)) * (Qmax ^ 79)) * (Tmax ^ 1)) + (((6306300 * (1 ^ 67)) * (Qmax ^ 15)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12882870)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 79 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-6306300)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 15 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_rzc47 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc47 ⟨67, 41, 16, ((((6306300 * (1 ^ 41)) * (Qmax ^ 15)) * (Tmax ^ 16)) + ((2927925 * (1 ^ 67)) * (Qmax ^ 41)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3))) ⟨67, 41, 16, ((((6306300 * (1 ^ 41)) * (Qmax ^ 15)) * (Tmax ^ 16)) + ((2927925 * (1 ^ 67)) * (Qmax ^ 41)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-6306300)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 15 hX1leaf)) (R.rel_pow 16 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (2927925)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 41 hX1leaf)))
lemma hR_rzc48 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc48 ⟨41, 41, 14, ((((4601025 * (1 ^ 41)) * (Qmax ^ 41)) * (Tmax ^ 14)) + (((5855850 * (1 ^ 28)) * (Qmax ^ 41)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨41, 41, 14, ((((4601025 * (1 ^ 41)) * (Qmax ^ 41)) * (Tmax ^ 14)) + (((5855850 * (1 ^ 28)) * (Qmax ^ 41)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4601025)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 41 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-5855850)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 41 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_rzc49 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc49 ⟨93, 3, 26, (((4379375 * (1 ^ 93)) * (Qmax ^ 3)) + (((13138125 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-4379375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 3 + MvPolynomial.C (-13138125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨93, 3, 26, (((4379375 * (1 ^ 93)) * (Qmax ^ 3)) + (((13138125 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-4379375)) (R.rel_pow 93 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-13138125)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_rzc50 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc50 ⟨67, 3, 40, ((((14589575 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 14)) + (((28353325 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-14589575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-28353325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))) ⟨67, 3, 40, ((((14589575 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 14)) + (((28353325 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-14589575)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-28353325)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 40 hX2leaf)))
lemma hR_rzc51 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc51 ⟨67, 3, 4, ((((4954950 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 2)) + (((4954950 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 4)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 4)) ⟨67, 3, 4, ((((4954950 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 2)) + (((4954950 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 4)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4954950)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 2 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4954950)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 3 hX1leaf)) (R.rel_pow 4 hX2leaf)))
lemma hR_rzc52 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc52 ⟨54, 29, 26, ((((8783775 * (1 ^ 41)) * (Qmax ^ 29)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 29)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨54, 29, 26, ((((8783775 * (1 ^ 41)) * (Qmax ^ 29)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 29)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-8783775)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (4601025)) (R.rel_pow 54 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc53 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc53 ⟨67, 29, 15, ((((7452900 * (1 ^ 28)) * (Qmax ^ 29)) * (Tmax ^ 15)) + ((2927925 * (1 ^ 67)) * (Qmax ^ 17)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1))) ⟨67, 29, 15, ((((7452900 * (1 ^ 28)) * (Qmax ^ 29)) * (Tmax ^ 15)) + ((2927925 * (1 ^ 67)) * (Qmax ^ 17)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-7452900)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 29 hX1leaf)) (R.rel_pow 15 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (2927925)) (R.rel_pow 67 hX0leaf)) (R.rel_pow 17 hX1leaf)))
lemma hR_rzc54 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc54 ⟨41, 17, 14, ((((4601025 * (1 ^ 41)) * (Qmax ^ 17)) * (Tmax ^ 14)) + (((5855850 * (1 ^ 28)) * (Qmax ^ 17)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨41, 17, 14, ((((4601025 * (1 ^ 41)) * (Qmax ^ 17)) * (Tmax ^ 14)) + (((5855850 * (1 ^ 28)) * (Qmax ^ 17)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-4601025)) (R.rel_pow 41 hX0leaf)) (R.rel_pow 17 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-5855850)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 17 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_rzc55 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc55 ⟨28, 19, 13, ((((16396380 * (1 ^ 28)) * (Qmax ^ 19)) * (Tmax ^ 13)) + (((12882870 * (1 ^ 28)) * (Qmax ^ 7)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨28, 19, 13, ((((16396380 * (1 ^ 28)) * (Qmax ^ 19)) * (Tmax ^ 13)) + (((12882870 * (1 ^ 28)) * (Qmax ^ 7)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-16396380)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 19 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12882870)) (R.rel_pow 28 hX0leaf)) (R.rel_pow 7 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc56 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc56 ⟨107, 0, 39, (((3557400 * (1 ^ 107)) * (Tmax ^ 13)) + ((14229600 * (1 ^ 81)) * (Tmax ^ 39)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 8) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-14229600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) ⟨107, 0, 39, (((3557400 * (1 ^ 107)) * (Tmax ^ 13)) + ((14229600 * (1 ^ 81)) * (Tmax ^ 39)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-3557400)) (R.rel_pow 107 hX0leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (-14229600)) (R.rel_pow 81 hX0leaf)) (R.rel_pow 39 hX2leaf)))
lemma hR_rzc57 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc57 ⟨55, 52, 65, (((10672200 * (1 ^ 55)) * (Tmax ^ 65)) + (((18218200 * (1 ^ 29)) * (Qmax ^ 52)) * (Tmax ^ 39)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-18218200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))) ⟨55, 52, 65, (((10672200 * (1 ^ 55)) * (Tmax ^ 65)) + (((18218200 * (1 ^ 29)) * (Qmax ^ 52)) * (Tmax ^ 39)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (hCleaf (-10672200)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 65 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-18218200)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 52 hX1leaf)) (R.rel_pow 39 hX2leaf)))
lemma hR_rzc58 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc58 ⟨55, 52, 14, ((((28628600 * (1 ^ 42)) * (Qmax ^ 52)) * (Tmax ^ 14)) + (((9937200 * (1 ^ 55)) * (Qmax ^ 40)) * (Tmax ^ 13)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-28628600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-9937200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))) ⟨55, 52, 14, ((((28628600 * (1 ^ 42)) * (Qmax ^ 52)) * (Tmax ^ 14)) + (((9937200 * (1 ^ 55)) * (Qmax ^ 40)) * (Tmax ^ 13)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-28628600)) (R.rel_pow 42 hX0leaf)) (R.rel_pow 52 hX1leaf)) (R.rel_pow 14 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9937200)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 13 hX2leaf)))
lemma hR_rzc59 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc59 ⟨42, 40, 27, ((((22122100 * (1 ^ 29)) * (Qmax ^ 40)) * (Tmax ^ 27)) + (((10224500 * (1 ^ 42)) * (Qmax ^ 40)) * (Tmax ^ 2)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-22122100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-10224500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)) ⟨42, 40, 27, ((((22122100 * (1 ^ 29)) * (Qmax ^ 40)) * (Tmax ^ 27)) + (((10224500 * (1 ^ 42)) * (Qmax ^ 40)) * (Tmax ^ 2)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-22122100)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10224500)) (R.rel_pow 42 hX0leaf)) (R.rel_pow 40 hX1leaf)) (R.rel_pow 2 hX2leaf)))
lemma hR_rzc60 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc60 ⟨55, 16, 27, ((((8281000 * (1 ^ 55)) * (Qmax ^ 16)) * (Tmax ^ 13)) + (((20820800 * (1 ^ 29)) * (Qmax ^ 16)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-8281000 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-20820800 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨55, 16, 27, ((((8281000 * (1 ^ 55)) * (Qmax ^ 16)) * (Tmax ^ 13)) + (((20820800 * (1 ^ 29)) * (Qmax ^ 16)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-8281000)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-20820800)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_rzc61 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc61 ⟨55, 16, 2, ((((12269400 * (1 ^ 42)) * (Qmax ^ 16)) * (Tmax ^ 2)) + (((14314300 * (1 ^ 55)) * (Qmax ^ 4)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-12269400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-14314300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨55, 16, 2, ((((12269400 * (1 ^ 42)) * (Qmax ^ 16)) * (Tmax ^ 2)) + (((14314300 * (1 ^ 55)) * (Qmax ^ 4)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-12269400)) (R.rel_pow 42 hX0leaf)) (R.rel_pow 16 hX1leaf)) (R.rel_pow 2 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-14314300)) (R.rel_pow 55 hX0leaf)) (R.rel_pow 4 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc62 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc62 ⟨69, 13, 26, ((((22493900 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 15)) + (((10685675 * (1 ^ 69)) * (Qmax ^ 13)) * (Tmax ^ 26)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-22493900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (-10685675 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))) ⟨69, 13, 26, ((((22493900 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 15)) + (((10685675 * (1 ^ 69)) * (Qmax ^ 13)) * (Tmax ^ 26)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-22493900)) (R.rel_pow 29 hX0leaf)) (R.rel_pow 4 hX1leaf)) (R.rel_pow 15 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-10685675)) (R.rel_pow 69 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 26 hX2leaf)))
lemma hR_rzc63 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc63 ⟨82, 13, 52, ((((18043025 * (1 ^ 43)) * (Qmax ^ 13)) * (Tmax ^ 52)) + (((5780775 * (1 ^ 82)) * (Qmax ^ 13)) * (Tmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-18043025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-5780775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1)) ⟨82, 13, 52, ((((18043025 * (1 ^ 43)) * (Qmax ^ 13)) * (Tmax ^ 52)) + (((5780775 * (1 ^ 82)) * (Qmax ^ 13)) * (Tmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-18043025)) (R.rel_pow 43 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 52 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-5780775)) (R.rel_pow 82 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 1 hX2leaf)))
lemma hR_rzc64 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc64 ⟨95, 13, 27, ((((17342325 * (1 ^ 56)) * (Qmax ^ 13)) * (Tmax ^ 27)) + ((3678675 * (1 ^ 95)) * (Qmax ^ 1)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-17342325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-3678675 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 1)) ⟨95, 13, 27, ((((17342325 * (1 ^ 56)) * (Qmax ^ 13)) * (Tmax ^ 27)) + ((3678675 * (1 ^ 95)) * (Qmax ^ 1)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-17342325)) (R.rel_pow 56 hX0leaf)) (R.rel_pow 13 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (-3678675)) (R.rel_pow 95 hX0leaf)) (R.rel_pow 1 hX1leaf)))
lemma hR_rzc65 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc65 ⟨69, 1, 26, ((((11036025 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 26)) + (((11286275 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-11036025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-11286275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨69, 1, 26, ((((11036025 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 26)) + (((11286275 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-11036025)) (R.rel_pow 69 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 26 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-11286275)) (R.rel_pow 69 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_rzc66 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc66 ⟨43, 1, 65, ((((22847825 * (1 ^ 43)) * (Qmax ^ 1)) * (Tmax ^ 40)) + ((216432216 * (1 ^ 31)) * (Tmax ^ 65)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-22847825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))) ⟨43, 1, 65, ((((22847825 * (1 ^ 43)) * (Qmax ^ 1)) * (Tmax ^ 40)) + ((216432216 * (1 ^ 31)) * (Tmax ^ 65)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-22847825)) (R.rel_pow 43 hX0leaf)) (R.rel_pow 1 hX1leaf)) (R.rel_pow 40 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (216432216)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 65 hX2leaf)))
lemma hR_rzc67 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc67 ⟨44, 26, 39, ((((7452900 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 39)) + (((11711700 * (1 ^ 44)) * (Qmax ^ 26)) * (Tmax ^ 14)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-11711700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))) ⟨44, 26, 39, ((((7452900 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 39)) + (((11711700 * (1 ^ 44)) * (Qmax ^ 26)) * (Tmax ^ 14)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-7452900)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 39 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-11711700)) (R.rel_pow 44 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 14 hX2leaf)))
lemma hR_rzc68 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc68 ⟨31, 26, 27, ((((41621580 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 27)) + (((13873860 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 3)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3)) ⟨31, 26, 27, ((((41621580 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 27)) + (((13873860 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 3)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (41621580)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 27 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (13873860)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 26 hX1leaf)) (R.rel_pow 3 hX2leaf)))
lemma hR_rzc69 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc69 ⟨57, 14, 27, ((((7452900 * (1 ^ 57)) * (Qmax ^ 14)) * (Tmax ^ 13)) + (((17567550 * (1 ^ 31)) * (Qmax ^ 14)) * (Tmax ^ 27)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-17567550 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))) ⟨57, 14, 27, ((((7452900 * (1 ^ 57)) * (Qmax ^ 14)) * (Tmax ^ 13)) + (((17567550 * (1 ^ 31)) * (Qmax ^ 14)) * (Tmax ^ 27)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-7452900)) (R.rel_pow 57 hX0leaf)) (R.rel_pow 14 hX1leaf)) (R.rel_pow 13 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-17567550)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 14 hX1leaf)) (R.rel_pow 27 hX2leaf)))
lemma hR_rzc70 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc70 ⟨44, 40, 2, ((((9202050 * (1 ^ 44)) * (Qmax ^ 14)) * (Tmax ^ 2)) + ((25765740 * (1 ^ 44)) * (Qmax ^ 40)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3))) ⟨44, 40, 2, ((((9202050 * (1 ^ 44)) * (Qmax ^ 14)) * (Tmax ^ 2)) + ((25765740 * (1 ^ 44)) * (Qmax ^ 40)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9202050)) (R.rel_pow 44 hX0leaf)) (R.rel_pow 14 hX1leaf)) (R.rel_pow 2 hX2leaf)) (R.rel_mul (R.rel_mul (hCleaf (25765740)) (R.rel_pow 44 hX0leaf)) (R.rel_pow 40 hX1leaf)))
lemma hR_rzc71 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc71 ⟨57, 2, 15, ((((5855850 * (1 ^ 57)) * (Qmax ^ 2)) * (Tmax ^ 1)) + (((9202050 * (1 ^ 31)) * (Qmax ^ 2)) * (Tmax ^ 15)))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))) ⟨57, 2, 15, ((((5855850 * (1 ^ 57)) * (Qmax ^ 2)) * (Tmax ^ 1)) + (((9202050 * (1 ^ 31)) * (Qmax ^ 2)) * (Tmax ^ 15)))⟩
  exact (R.rel_add (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-5855850)) (R.rel_pow 57 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 1 hX2leaf)) (R.rel_mul (R.rel_mul (R.rel_mul (hCleaf (-9202050)) (R.rel_pow 31 hX0leaf)) (R.rel_pow 2 hX1leaf)) (R.rel_pow 15 hX2leaf)))
lemma hR_rzc72 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przc72 ⟨44, 16, 0, ((25765740 * (1 ^ 44)) * (Qmax ^ 16))⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax (MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1)) ⟨44, 16, 0, ((25765740 * (1 ^ 44)) * (Qmax ^ 16))⟩
  exact (R.rel_mul (R.rel_mul (hCleaf (25765740)) (R.rel_pow 44 hX0leaf)) (R.rel_pow 16 hX1leaf))
lemma hR_rzg0 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg0 ⟨104, 117, 91, Mrzg0 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc0 + Przc1) + Przc2) + Przc3) + Przc4) + Przc5) + Przc6) + Przc7)) ⟨104, 117, 91, Mrzg0 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc0) (hR_rzc1)) (hR_rzc2)) (hR_rzc3)) (hR_rzc4)) (hR_rzc5)) (hR_rzc6)) (hR_rzc7))
lemma hR_rzg1 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg1 ⟨65, 81, 79, Mrzg1 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc8 + Przc9) + Przc10) + Przc11) + Przc12) + Przc13) + Przc14) + Przc15)) ⟨65, 81, 79, Mrzg1 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc8) (hR_rzc9)) (hR_rzc10)) (hR_rzc11)) (hR_rzc12)) (hR_rzc13)) (hR_rzc14)) (hR_rzc15))
lemma hR_rzg2 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg2 ⟨144, 78, 104, Mrzg2 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc16 + Przc17) + Przc18) + Przc19) + Przc20) + Przc21) + Przc22) + Przc23)) ⟨144, 78, 104, Mrzg2 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc16) (hR_rzc17)) (hR_rzc18)) (hR_rzc19)) (hR_rzc20)) (hR_rzc21)) (hR_rzc22)) (hR_rzc23))
lemma hR_rzg3 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg3 ⟨105, 78, 39, Mrzg3 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc24 + Przc25) + Przc26) + Przc27) + Przc28) + Przc29) + Przc30) + Przc31)) ⟨105, 78, 39, Mrzg3 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc24) (hR_rzc25)) (hR_rzc26)) (hR_rzc27)) (hR_rzc28)) (hR_rzc29)) (hR_rzc30)) (hR_rzc31))
lemma hR_rzg4 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg4 ⟨106, 39, 91, Mrzg4 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc32 + Przc33) + Przc34) + Przc35) + Przc36) + Przc37) + Przc38) + Przc39)) ⟨106, 39, 91, Mrzg4 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc32) (hR_rzc33)) (hR_rzc34)) (hR_rzc35)) (hR_rzc36)) (hR_rzc37)) (hR_rzc38)) (hR_rzc39))
lemma hR_rzg5 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg5 ⟨106, 91, 79, Mrzg5 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc40 + Przc41) + Przc42) + Przc43) + Przc44) + Przc45) + Przc46) + Przc47)) ⟨106, 91, 79, Mrzg5 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc40) (hR_rzc41)) (hR_rzc42)) (hR_rzc43)) (hR_rzc44)) (hR_rzc45)) (hR_rzc46)) (hR_rzc47))
lemma hR_rzg6 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg6 ⟨93, 41, 40, Mrzg6 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc48 + Przc49) + Przc50) + Przc51) + Przc52) + Przc53) + Przc54) + Przc55)) ⟨93, 41, 40, Mrzg6 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc48) (hR_rzc49)) (hR_rzc50)) (hR_rzc51)) (hR_rzc52)) (hR_rzc53)) (hR_rzc54)) (hR_rzc55))
lemma hR_rzg7 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg7 ⟨107, 52, 65, Mrzg7 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc56 + Przc57) + Przc58) + Przc59) + Przc60) + Przc61) + Przc62) + Przc63)) ⟨107, 52, 65, Mrzg7 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc56) (hR_rzc57)) (hR_rzc58)) (hR_rzc59)) (hR_rzc60)) (hR_rzc61)) (hR_rzc62)) (hR_rzc63))
lemma hR_rzg8 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg8 ⟨95, 40, 65, Mrzg8 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((Przc64 + Przc65) + Przc66) + Przc67) + Przc68) + Przc69) + Przc70) + Przc71)) ⟨95, 40, 65, Mrzg8 Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzc64) (hR_rzc65)) (hR_rzc66)) (hR_rzc67)) (hR_rzc68)) (hR_rzc69)) (hR_rzc70)) (hR_rzc71))
lemma hR_rzg9 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Przg9 ⟨44, 16, 0, Mrzg9 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax (Przc72) ⟨44, 16, 0, Mrzg9 Qmax Tmax⟩
  exact (hR_rzc72)
lemma hR_rz {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax Prz ⟨144, 117, 104, Mrz Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax ((((((((((Przg0 + Przg1) + Przg2) + Przg3) + Przg4) + Przg5) + Przg6) + Przg7) + Przg8) + Przg9)) ⟨144, 117, 104, Mrz Qmax Tmax⟩
  exact (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (R.rel_add (hR_rzg0) (hR_rzg1)) (hR_rzg2)) (hR_rzg3)) (hR_rzg4)) (hR_rzg5)) (hR_rzg6)) (hR_rzg7)) (hR_rzg8)) (hR_rzg9))
lemma hR_V000002 {Qmax Tmax : ℕ} : RespectsBound Qmax Tmax PV000002 ⟨144, 117, 104, MV000002 Qmax Tmax⟩ := by
  have R := respectsBoundRel Qmax Tmax
  show RespectsBound Qmax Tmax (((PLz - (PFz * Pqz)) - Prz)) ⟨144, 117, 104, MV000002 Qmax Tmax⟩
  exact (R.rel_sub (R.rel_sub (hR_Lz) (R.rel_mul (hR_Fz) (hR_qz))) (hR_rz))

theorem solution :
    RespectsBound 59 52 PV000002 ⟨144, 117, 104, MV000002 59 52⟩ := hR_V000002
