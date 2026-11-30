-- Prove2me | solution 1 for GlobalTheory.VandermondeAntisym.det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:04.023601+00:00
-- url     : https://prove2.me/submissions/2922b32b-2081-4629-821a-2f696950893d

import Mathlib
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Theorems.hex_6e.hex_d8.Thm_GlobalTheory_VandermondeAntisym_prod_Ioi_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.VandermondeAntisym
namespace GlobalTheory.VandermondeAntisym
theorem _root_.solution (n : ℕ) :
    (Matrix.of fun i j : Fin n => (-X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (j : ℕ))).det =
      ∏ i : Fin n, ∏ i' ∈ Finset.Ioi i, ((X i' : MvPolynomial (Fin n) ℝ) - X i) := by
  have h : (Matrix.of fun i j : Fin n => (-X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - (j : ℕ))) =
      (Matrix.vandermonde (fun i : Fin n => (-X (Fin.rev i) : MvPolynomial (Fin n) ℝ))).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    rw [Nat.sub_sub, Nat.add_comm 1]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde]
  rw [← prod_Ioi_rev]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [Fin.rev_rev]; ring
end GlobalTheory.VandermondeAntisym
