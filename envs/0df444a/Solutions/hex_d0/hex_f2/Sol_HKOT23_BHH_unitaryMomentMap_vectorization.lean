-- Prove2me | solution 1 for HKOT23.BHH.unitaryMomentMap_vectorization
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:33:06.14123+00:00
-- url     : https://prove2.me/submissions/e9473e5f-8af8-49c1-90e2-4e9db72495fa

import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)



theorem tpeMomentMatrix_tensor_entry {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (x y : HKOT23.MomentIndex d k) :
    HKOT23.tpeMomentMatrix A x y=
      tensorPower A (k+1) (momentPairEquiv d k x).1 (momentPairEquiv d k y).1*
        star (tensorPower A (k+1) (momentPairEquiv d k x).2 (momentPairEquiv d k y).2) := by
  simp only [HKOT23.tpeMomentMatrix,Matrix.of_apply,tensorPower,momentPairEquiv,Equiv.coe_fn_mk,
    Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,star_mul,star_prod,
    Finset.prod_mul_distrib]
  ring

/-- Vectorization turns conjugation into the tensor-square action. -/
theorem paired_matrix_action {I : Type*} [Fintype I] (A M : Matrix I I ℂ)
    (z : I × I) :
    Matrix.mulVec (fun x y : I × I => A x.1 y.1*star (A x.2 y.2))
      (fun y => M y.1 y.2) z=(A*M*A.conjTranspose) z.1 z.2 := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring













end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem solution {d k : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin (k+1) → Fin d) (Fin (k+1) → Fin d) ℂ) :
    HKOT23.unitaryMomentMap d k U (HKOT23.BHH.momentVectorization d k M)=
      HKOT23.BHH.momentVectorization d k
        (tensorPower U.val (k+1)*M*(tensorPower U.val (k+1)).conjTranspose) := by
  classical
  ext x
  change (∑ y : HKOT23.MomentIndex d k,HKOT23.tpeMomentMatrix U.val x y*
    M (HKOT23.BHH.momentPairEquiv d k y).1 (HKOT23.BHH.momentPairEquiv d k y).2)=_
  simp_rw [HKOT23.BHH.tpeMomentMatrix_tensor_entry]
  let A := tensorPower U.val (k+1)
  let e := HKOT23.BHH.momentPairEquiv d k
  calc
    _ = ∑ z : (Fin (k+1) → Fin d) × (Fin (k+1) → Fin d),
        (A (e x).1 z.1*star (A (e x).2 z.2))*M z.1 z.2 :=
      Equiv.sum_comp e _
    _ = (A*M*A.conjTranspose) (e x).1 (e x).2 := HKOT23.BHH.paired_matrix_action A M (e x)
