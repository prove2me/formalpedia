-- Prove2me | Theorems.hex_03.hex_43.Thm_GlobalTheory_TransUnit_unitSeriesValueTwoPoints_substitution
-- name    : GlobalTheory.TransUnit.unitSeriesValueTwoPoints_substitution
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:25:55.832829+00:00
-- url     : https://prove2.me/theorems/0343f859-b2ee-56fd-822c-b9b900d975ad
-- title:
--   Trans Unit: unit Series Value Two Points substitution
-- statement:
--   The Trans Unit construction uses the unit Series Value Two Points substitution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SmallPointsSubstitutionAlgHomSinglePoint.lean#L221-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SmallPointsSubstitutionAlgHomSinglePoint.lean#L221-L225

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModule
import Definitions.hex_50.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScale
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Definitions.hex_2a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TruncationFramesLocalSeries
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts
open GlobalTheory GlobalTheory.TransUnit
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}

theorem GlobalTheory.TransUnit.unitSeriesValueTwoPoints_substitution (b : Fin m → Sm B n) (f : (PS V 2 d)ˣ) (x y : Sm B m) :
    u2 f (Sm.sub b x) (Sm.sub b y) = evU b (u2 f x y) := by sorry
