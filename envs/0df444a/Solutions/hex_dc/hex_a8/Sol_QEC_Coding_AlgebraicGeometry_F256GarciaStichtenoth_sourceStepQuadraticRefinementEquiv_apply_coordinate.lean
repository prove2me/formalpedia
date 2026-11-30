-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceStepQuadraticRefinementEquiv_apply_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:04:47.090195+00:00
-- url     : https://prove2.me/submissions/c66ab3e0-2f78-4e11-bd9c-eb9a4396a358

import Definitions.hex_67.hex_9b.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticTower
import Definitions.hex_76.hex_b7.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceStep
import Definitions.hex_45.hex_83.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticRefinement
import Theorems.hex_10.hex_37.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_algebraMap_quadraticArtinSchreierUniformizer
import Theorems.hex_37.hex_e4.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_algebraMap_sourceStepUniformizer
import Theorems.hex_de.hex_84.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_quadraticArtinSchreierIntegralRoot
import Theorems.hex_a2.hex_37.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_quadraticArtinSchreierIntegralUniformizer
import Theorems.hex_fc.hex_e0.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_sourceStepIntegralRoot
import Theorems.hex_f6.hex_1b.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_sourceStepIntegralUniformizer
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.algebraMap_quadraticArtinSchreierUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.algebraMap_sourceStepUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_quadraticArtinSchreierIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_quadraticArtinSchreierIntegralUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_sourceStepIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_sourceStepIntegralUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply


section
open Polynomial
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
universe u
variable {K : Type u} [Field K] [Algebra F256 K]
@[simp]
private theorem sourceStepToQuadraticRefinementHom_apply_root
    (P : GlobalPlace F256 K) (x : K) (hx : P.order x = -1) :
    sourceStepToQuadraticRefinementHom P x hx
        (sourceStepReciprocalRoot P x hx) =
      (quadraticArtinSchreierTowerCoordinate P (sourceStepRhs x)
        (sourceStepRhs_order P x hx) 4)⁻¹ := by
  dsimp only [sourceStepToQuadraticRefinementHom, sourceStepReciprocalRoot]
  erw [AdjoinRoot.liftAlgHom_root]
@[simp]
private theorem sourceStepQuadraticRefinementEquiv_apply
    (P : GlobalPlace F256 K) (x : K) (hx : P.order x = -1)
    (z : SourceStepField P x hx) :
    sourceStepQuadraticRefinementEquiv P x hx z =
      sourceStepToQuadraticRefinementHom P x hx z := by
  dsimp only [sourceStepQuadraticRefinementEquiv]
  erw [AlgEquiv.ofBijective_apply]
end
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
end

set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
universe u
variable {K : Type u} [Field K] [Algebra F256 K]
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution
    (P : GlobalPlace F256 K) (x : K) (hx : P.order x = -1) :
    sourceStepQuadraticRefinementEquiv P x hx
        (sourceStepCoordinate P x hx) =
      quadraticArtinSchreierTowerCoordinate P (sourceStepRhs x)
        (sourceStepRhs_order P x hx) 4 := by
  rw [sourceStepCoordinate, map_inv₀]
  rw [sourceStepQuadraticRefinementEquiv_apply,
    sourceStepToQuadraticRefinementHom_apply_root, inv_inv]
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
