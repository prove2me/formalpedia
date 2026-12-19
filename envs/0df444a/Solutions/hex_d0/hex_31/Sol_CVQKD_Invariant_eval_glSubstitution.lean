-- Prove2me | solution 1 for CVQKD.Invariant.eval_glSubstitution
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:09.078255+00:00
-- url     : https://prove2.me/submissions/50c98945-591b-476a-8331-8ea7e40847bc

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem solution (n : ℕ) (g : GeneralLinearModes n) (C D : Columns n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    eval (configuration n C D) (glSubstitution n g p) =
      eval (configuration n ((g : Matrix (Fin n) (Fin n) ℂ).transpose * C)
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) * D)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [glSubstitution]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, hp]
    congr 1
    rcases m with ⟨r,i⟩ | ⟨r,i⟩ <;>
      simp [glSubstitution, linearSubstitution_X, bankMatrix, Matrix.kronecker,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_smul,
        configuration, Matrix.mul_apply, Matrix.transpose_apply]
