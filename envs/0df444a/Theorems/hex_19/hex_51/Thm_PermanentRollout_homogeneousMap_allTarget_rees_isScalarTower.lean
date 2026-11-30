-- Prove2me | Theorems.hex_19.hex_51.Thm_PermanentRollout_homogeneousMap_allTarget_rees_isScalarTower
-- name    : PermanentRollout.homogeneousMap_allTarget_rees_isScalarTower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.133993+00:00
-- url     : https://prove2.me/theorems/19514a97-cbf5-4da3-a168-31aedfa9646c
-- title:
--   PermanentRollout.homogeneousMap_allTarget_rees_isScalarTower
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped nonZeroDivisors Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
open scoped BigOperators
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
open scoped BigOperators
open scoped Pointwise
open scoped BigOperators
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Pointwise BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.homogeneousMap_allTarget_rees_isScalarTower
    {k : ℕ} (F : Fin k → MvPolynomial (Fin k) ℂ)
    (target : Fin k → ℂ) (e : ℕ) (he : 0 < e)
    (hF : ∀ i, (F i).IsHomogeneous e)
    (hzero : ∀ point : Fin k → ℂ,
      (∀ i, MvPolynomial.eval point (F i) = 0) ↔ point = 0) :
    @IsScalarTower
      (homogeneousMapSubalgebra F)
      (Polynomial ℂ)
      (homogeneousMapAllTargetReesQuotient F target e)
      (@Algebra.toSMul
        (homogeneousMapSubalgebra F) (Polynomial ℂ)
        inferInstance inferInstance
        (homogeneousMapReesTargetHom
          F e he hF hzero target).toRingHom.toAlgebra)
      (@Algebra.toSMul
        (Polynomial ℂ) (homogeneousMapAllTargetReesQuotient F target e)
        inferInstance inferInstance
        (homogeneousMapAllTargetReesParameterAlgebra F target e))
      (@Algebra.toSMul
        (homogeneousMapSubalgebra F)
        (homogeneousMapAllTargetReesQuotient F target e)
        inferInstance inferInstance
        (homogeneousMapAllTargetReesSourceAlgebra F target e)) := by sorry
