-- Prove2me | Theorems.hex_46.hex_d6.Thm_P2M_GlobalTheory_PsiEvenCoordUnit_alg__a25d92d4fe92
-- name    : P2M_GlobalTheory_PsiEvenCoordUnit_alg__a25d92d4fe92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:47:28.252489+00:00
-- url     : https://prove2.me/theorems/46d6dc11-2299-5c3f-be64-06e4e0a7bd1b
-- title:
--   P2 M Global Theory Psi Even Coord Unit alg  a25d92d4fe92: P2 M Global Theory Psi Even Coord Unit alg  a25d92d4fe92
-- statement:
--   The P2 M Global Theory Psi Even Coord Unit alg  a25d92d4fe92 construction uses the P2 M Global Theory Psi Even Coord Unit alg  a25d92d4fe92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEvenCoordinatesNegDifferByUnit.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEvenCoordinatesNegDifferByUnit.lean#L24-L26

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_77.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiCoordinateEqUnitMulTauCoordinate
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEvenCoordinatesNegDifferByUnit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.PsiEvenCoordUnit
open GlobalTheory.PeriodBalance GlobalTheory.PsiTauCoordRel

theorem P2M_GlobalTheory_PsiEvenCoordUnit_alg__a25d92d4fe92 {G : Type} [CommGroup G] (a b c x y : G) (h : b * y * c = a * x) : y = a * b⁻¹ * c⁻¹ * x := by sorry

alias «GlobalTheory».«PsiEvenCoordUnit».«alg'» := P2M_GlobalTheory_PsiEvenCoordUnit_alg__a25d92d4fe92
