-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.quadraticArtinSchreierTower_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:01:48.883138+00:00
-- url     : https://prove2.me/submissions/7f46978b-836f-400f-821d-3cef5cdb3cb0

import Definitions.hex_f9.hex_17.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticStepDifferent
import Definitions.hex_67.hex_9b.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticTower
import Theorems.hex_0e.hex_68.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_quadraticArtinSchreierTowerStep_finrank
import Theorems.hex_10.hex_37.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_algebraMap_quadraticArtinSchreierUniformizer
import Theorems.hex_de.hex_84.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_quadraticArtinSchreierIntegralRoot
import Theorems.hex_a2.hex_37.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_quadraticArtinSchreierIntegralUniformizer
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.algebraMap_quadraticArtinSchreierUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_quadraticArtinSchreierIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_quadraticArtinSchreierIntegralUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
universe u
variable {K : Type u} [Field K] [Algebra F256 K]
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution
    (P : GlobalPlace F256 K) (a : K) (ha : P.order a = -1) (i : ℕ) :
    Module.finrank K (QuadraticArtinSchreierTowerField P a ha i) = 2 ^ i := by
  induction i with
  | zero =>
      change Module.finrank K K = 1
      simp
  | succ i ih =>
      letI : IsScalarTower K
          (QuadraticArtinSchreierTowerField P a ha i)
          (QuadraticArtinSchreierTowerField P a ha (i + 1)) :=
        IsScalarTower.of_algebraMap_eq' rfl
      calc
        Module.finrank K (QuadraticArtinSchreierTowerField P a ha (i + 1)) =
            Module.finrank K (QuadraticArtinSchreierTowerField P a ha i) *
              Module.finrank (QuadraticArtinSchreierTowerField P a ha i)
                (QuadraticArtinSchreierTowerField P a ha (i + 1)) :=
          (Module.finrank_mul_finrank K
            (QuadraticArtinSchreierTowerField P a ha i)
            (QuadraticArtinSchreierTowerField P a ha (i + 1))).symm
        _ = 2 ^ i * 2 := by
          rw [ih, quadraticArtinSchreierTowerStep_finrank]
        _ = 2 ^ (i + 1) := by rw [pow_succ]
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
