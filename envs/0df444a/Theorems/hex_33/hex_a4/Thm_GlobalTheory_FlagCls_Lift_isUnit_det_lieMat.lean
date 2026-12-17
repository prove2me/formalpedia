-- Prove2me | Theorems.hex_33.hex_a4.Thm_GlobalTheory_FlagCls_Lift_isUnit_det_lieMat
-- name    : GlobalTheory.FlagCls.Lift.isUnit_det_lieMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:04.623585+00:00
-- url     : https://prove2.me/theorems/33a49a8a-f449-5e4b-81c0-6c4b7f482a6b
-- title:
--   Lift: is Unit det lie Mat
-- statement:
--   The Lift construction uses the is Unit det lie Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagFamilyHeight.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagFamilyHeight.lean#L20-L27

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightSecond
import Definitions.hex_bb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfInvertibleMatrixStatement
import Definitions.hex_ac.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixStepIsomorphismStatement
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixTransportFibreStatement
import Definitions.hex_e8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleRankDualStatement
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyHeight
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.Lift

theorem GlobalTheory.FlagCls.Lift.isUnit_det_lieMat (dual : Bool) {r : ℕ} {K : Type} [CommRing K] {d : Matrix (Fin r) (Fin r) K}
    (hd : IsUnit d.det) : IsUnit (lieMat dual d).det := by sorry
