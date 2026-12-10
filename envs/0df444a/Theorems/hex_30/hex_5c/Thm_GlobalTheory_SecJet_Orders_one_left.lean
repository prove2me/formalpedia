-- Prove2me | Theorems.hex_30.hex_5c.Thm_GlobalTheory_SecJet_Orders_one_left
-- name    : GlobalTheory.SecJet.Orders.one_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:41:18.610938+00:00
-- url     : https://prove2.me/theorems/305c2886-8ff7-5a14-ba61-69a0f52517e8
-- title:
--   Orders: one left
-- statement:
--   The Orders construction uses the one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L306-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L306-L306

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6f.hex_7e.Thm_GlobalTheory_DensePol_one_left
import Theorems.hex_74.hex_ba.Thm_GlobalTheory_LocLift_one_left
import Theorems.hex_66.hex_84.Thm_GlobalTheory_NormTheta_one_left
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_PowUnif_one_left
import Theorems.hex_f9.hex_3b.Thm_GlobalTheory_QuotTriple_one_left
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_TorsFrameInt_one_left
import Theorems.hex_88.hex_83.Thm_GlobalTheory_TorsFrame_one_left
import Theorems.hex_a3.hex_84.Thm_GlobalTheory_UT_PullMul_one_left
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_ZH_TorsFrame_one_left
import Theorems.hex_34.hex_62.Thm_GlobalTheory_ZM_NearBuild_Fibre_one_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.Orders
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.SecJet.Orders.one_left : (1 : epsR R ⟶ G).left = spMap (algebraMap R (DualNumber R)) ≫ orig G := by sorry
