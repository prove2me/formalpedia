-- Prove2me | solution 1 for GlobalTheory.Harm.colActHom_colDerM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:31:35.846079+00:00
-- url     : https://prove2.me/submissions/d87e2511-694e-49bb-8332-6150e37bcf30

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_Harm_colDerM_X_xVar
import Theorems.hex_4a.hex_34.Thm_GlobalTheory_Harm_colDerM_X_yVar
import Theorems.hex_cf.hex_50.Thm_GlobalTheory_Harm_colDerM_xForm
import Theorems.hex_7e.hex_0a.Thm_GlobalTheory_Harm_colDerM_yForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
variable [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (g : T → GL κ R) (t : T) (X : Matrix κ κ R) (P : Poly R T p q κ) :
    colActHom g (colDerM t X P) =
      colDerM t ((g t : Matrix κ κ R) * X * (((g t)⁻¹ : GL κ R) : Matrix κ κ R)) (colActHom g P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [colActHom, algHom_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    have hgen : colActHom g (colDerM t X (MvPolynomial.X v)) =
        colDerM t ((g t : Matrix κ κ R) * X * (((g t)⁻¹ : GL κ R) : Matrix κ κ R))
          (colActHom g (MvPolynomial.X v)) := by
      obtain ⟨t', a | b, j⟩ := v
      · rw [colDerM_X_xVar]
        simp only [colActHom, colSubst_X_xVar, colDerM_xForm]
        split_ifs with h
        · subst h
          rw [colSubst_xForm]
          congr 1
          have key : ∀ (M N : Matrix κ κ R) (j : κ), M j ᵥ* N = (M * N) j := fun M N j => by
            ext i; simp [vecMul, dotProduct, mul_apply]
          rw [key, key, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        · simp
      · rw [colDerM_X_yVar]
        simp only [colActHom, colSubst_X_yVar, colDerM_yForm]
        split_ifs with h
        · subst h
          rw [map_neg, colSubst_yForm]
          congr 2
          have key : ∀ (M N : Matrix κ κ R) (j : κ), (M *ᵥ fun r => N r j) = fun r => (M * N) r j :=
            fun M N j => by ext i; simp [mulVec, dotProduct, mul_apply]
          rw [key, key, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        · simp
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, hP, hgen]
end GlobalTheory.Harm
