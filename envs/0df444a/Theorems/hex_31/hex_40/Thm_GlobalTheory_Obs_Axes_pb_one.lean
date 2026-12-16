-- Prove2me | Theorems.hex_31.hex_40.Thm_GlobalTheory_Obs_Axes_pb_one
-- name    : GlobalTheory.Obs.Axes.pb_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:11:08.348662+00:00
-- url     : https://prove2.me/theorems/31404f67-6791-5cc7-bf26-ae2385694445
-- title:
--   Axes: pb one
-- statement:
--   The Axes construction uses the pb one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AxesO1OfProjectiveRankCup.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AxesO1OfProjectiveRankCup.lean#L78-L81

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafPullbackRelationsBasicStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1VanishStatement
import Definitions.hex_52.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxesO1OfProjectiveRankCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Axes
variable {R : Type} [CommRing R]

theorem GlobalTheory.Obs.Axes.pb_one (Y A : Over (Sp R)) [GrpObj A] (u : Y ⟶ 𝟙_ (Over (Sp R))) (a : HO1 A.hom) :
    pb (u ≫ η[A]) a = 0 := by sorry
