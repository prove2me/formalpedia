-- Prove2me | solution 1 for GlobalTheory.LamF.lamDegSt_logOm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:09.961169+00:00
-- url     : https://prove2.me/submissions/43355566-185f-4697-8eb1-4157df989fa4

import Mathlib
import Definitions.hex_db.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieLineDegreeOfEigenLineDegreeFormulaStatement
import Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEigenLineDegreeFormulaStatement
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmEllipticCurveExistsOfUniformisationStatement
import Definitions.hex_d6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvrStatement
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamDegStLogOm
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_T_cmEigenLine_degreeFormula
import Theorems.hex_7c.hex_f4.Thm_GlobalTheory_T_cmEllipticCurve_exists_of_uniformisation
import Theorems.hex_57.hex_dd.Thm_GlobalTheory_T_cmLieLineDegree_of_eigenLineDegreeFormula
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_T_semiAbelian_hom_extends_uniquely_over_dvr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
theorem solution : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [NeZero H.d] (χ : DirichletCharacter ℂ H.d), IsKroneckerChar χ → LamDegSt H (logOm E χ).re := by
  exact fun hΘ hL =>
    GlobalTheory.T.cmLieLineDegree_of_eigenLineDegreeFormula
      (GlobalTheory.T.cmEigenLine_degreeFormula (GlobalTheory.T.cmEllipticCurve_exists_of_uniformisation hΘ hL.polBaseChange GlobalTheory.T.semiAbelian_hom_extends_uniquely_over_dvr) hΘ hL GlobalTheory.T.semiAbelian_hom_extends_uniquely_over_dvr) hΘ hL
