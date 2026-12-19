-- Prove2me | solution 1 for CVQKD.Invariant.regroupedPassive_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:57.566326+00:00
-- url     : https://prove2.me/submissions/928dc7df-09db-4771-b2e5-d86af776c2d9

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

omit [DecidableEq M] [DecidableEq N] in
private theorem rename_linearSubstitution (e : M ≃ N) (A : Matrix M M ℂ)
    (p : MvPolynomial M ℂ) :
    rename e (linearSubstitution A p) =
      linearSubstitution (A.submatrix e.symm e.symm) (rename e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, linearSubstitution_X, map_sum, map_smul, rename_X, hp]
    congr 1
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      (Equiv.sum_comp e (fun j => A (e.symm j) i • X j))
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

theorem solution (n : ℕ) (U : ModeUnitary n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    modeRename (regroupABCopy n) (passiveAction n U (polynomialVector p)) =
      polynomialVector (linearSubstitution
        (Matrix.fromBlocks (abMatrix n U) 0 0 ((abMatrix n U).map (starRingEnd ℂ)))
        (rename (regroupABCopy n) p)) := by
  rw [passiveAction_polynomial, modeRename_polynomial, rename_linearSubstitution,
    passiveMatrix_regroupABCopy]
