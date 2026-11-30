-- Prove2me | solution 1 for Matrix.eckartYoungMirsky_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:40.490034+00:00
-- url     : https://prove2.me/submissions/77354090-0d63-4b08-a0e1-e3409cc7efff

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_95.hex_ec.Thm_LinearMap_eckartYoungMirsky_hdp

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]
namespace Matrix
theorem _root_.solution
    (A : Matrix ι κ 𝕜) {n k : ℕ}
    (hArank : finrank 𝕜 A.toEuclideanLin.range = n) (hk : k ≤ n) :
    ∃ B : Matrix ι κ 𝕜,
      finrank 𝕜 B.toEuclideanLin.range = k ∧
        ‖(A.toEuclideanLin - B.toEuclideanLin).toContinuousLinearMap‖ = A.singularValues k ∧
          ∀ C : Matrix ι κ 𝕜, finrank 𝕜 C.toEuclideanLin.range = k →
            A.singularValues k ≤
              ‖(A.toEuclideanLin - C.toEuclideanLin).toContinuousLinearMap‖ := by
  obtain ⟨Blin, hBrank, hBerr, hBmin⟩ :=
    LinearMap.eckartYoungMirsky_hdp A.toEuclideanLin hArank hk
  let B : Matrix ι κ 𝕜 :=
    LinearMap.toMatrix (EuclideanSpace.basisFun κ 𝕜).toBasis
      (EuclideanSpace.basisFun ι 𝕜).toBasis Blin
  have hBlin : B.toEuclideanLin = Blin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix (EuclideanSpace.basisFun κ 𝕜).toBasis
      (EuclideanSpace.basisFun ι 𝕜).toBasis Blin
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hBlin]
    exact hBrank
  · rw [hBlin]
    exact hBerr
  · intro C hCrank
    exact hBmin C.toEuclideanLin hCrank
end Matrix
