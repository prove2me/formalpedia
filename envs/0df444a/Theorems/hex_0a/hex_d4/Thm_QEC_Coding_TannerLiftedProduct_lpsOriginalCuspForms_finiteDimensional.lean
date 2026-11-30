-- Prove2me | Theorems.hex_0a.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspForms_finiteDimensional
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalCuspForms_finiteDimensional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:21:51.609529+00:00
-- url     : https://prove2.me/theorems/0ad482aa-3848-44e7-9a97-61435a50c346
-- title:
--   Tanner Lifted Product: lps Original Cusp Forms finite Dimensional
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Cusp Forms finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGlobalDifferentialFiniteness.lean#L39-L45
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGlobalDifferentialFiniteness.lean#L39-L45

import Definitions.hex_db.hex_89.Def_QEC_Coding_ExpanderCodes_LPSOriginalRegularDifferentialFiniteness
import Definitions.hex_94.hex_29.Def_QEC_Coding_ExpanderCodes_LPSOriginalGlobalDifferentialFiniteness
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry
open QEC.Coding.TannerLiftedProduct
open CategoryTheory _root_.AlgebraicGeometry Opposite QEC.Coding.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry MatrixGroups UpperHalfPlane ModularForm Modular Manifold ContDiff
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] originalNativeGlobalComplexModule
include hpos hN

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalCuspForms_finiteDimensional :
    FiniteDimensional ℂ
      (CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) := by sorry
