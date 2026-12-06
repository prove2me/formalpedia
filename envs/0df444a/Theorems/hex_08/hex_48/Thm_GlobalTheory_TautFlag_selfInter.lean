-- Prove2me | Theorems.hex_08.hex_48.Thm_GlobalTheory_TautFlag_selfInter
-- name    : GlobalTheory.TautFlag.selfInter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:18:10.263193+00:00
-- url     : https://prove2.me/theorems/0848df84-bf27-56db-8d32-8d58697d4be6
-- title:
--   Taut Flag: self Inter
-- statement:
--   The Taut Flag construction uses the self Inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcMeasUniv.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcMeasUniv.lean#L20-L35

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1Statement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.HermFrame GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TautFlag

theorem GlobalTheory.TautFlag.selfInter (HC : GlobalTheory.Published.ArCalc) : haveI := ProjSpace.isRegSurf_line.isIntegral;
    (ProjSpace.hermitianTwistingSheaf ℤ 1).IsSelfInter (1 / 2) ∧ (ProjSpace.hermitianTwistingSheaf ℤ 1).dual.IsSelfInter (1 / 2) := by sorry
