-- Prove2me | solution 1 for HKOT23.BHH.orthonormalOperatorMatrix_norm
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:27.051019+00:00
-- url     : https://prove2.me/submissions/61359574-649f-49a9-ae0c-5c61b453bddb

import Definitions.hex_e5.hex_93.Def_HKOT23Verified_HKOT23TensorOperatorCoordinates
import Mathlib
section
set_option autoImplicit false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem orthonormalOperatorMatrix_apply {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (T : E →L[ℂ] E) (i j : I) :
    orthonormalOperatorMatrix b T i j=inner ℂ (b i) (T (b j)) := by
  rfl

theorem orthonormalOperatorMatrix_map {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (T : E →L[ℂ] E) :
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) (orthonormalOperatorMatrix b T)=
      b.repr.conjStarAlgEquiv T := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun I ℂ).toBasis.ext
  intro j
  ext i
  change ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) (orthonormalOperatorMatrix b T)
    ((EuclideanSpace.basisFun I ℂ) j)).ofLp i=
      (b.repr (T (b.repr.symm ((EuclideanSpace.basisFun I ℂ) j)))).ofLp i
  simp only [EuclideanSpace.basisFun_apply,
    Matrix.ofLp_toEuclideanCLM,
    b.repr_symm_single,OrthonormalBasis.repr_apply_apply]
  change (orthonormalOperatorMatrix b T).mulVec (Pi.single j 1) i=_
  simp [Matrix.mulVec_single,orthonormalOperatorMatrix_apply]









end HKOT23.BHH

end
set_option autoImplicit false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (T : E →L[ℂ] E) :
    ‖HKOT23.BHH.orthonormalOperatorMatrix b T‖=‖T‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,HKOT23.BHH.orthonormalOperatorMatrix_map]
  exact NonUnitalStarAlgHom.norm_map b.repr.conjStarAlgEquiv
    b.repr.conjStarAlgEquiv.injective T
