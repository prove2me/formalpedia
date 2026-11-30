-- Prove2me | Theorems.hex_36.hex_9a.Thm_GlobalTheory_GenLimit_gen_of_gen_pull
-- name    : GlobalTheory.GenLimit.gen_of_gen_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:27:14.332554+00:00
-- url     : https://prove2.me/theorems/369a8d19-6364-4d6d-bc5f-2e297a0eacca
-- title:
--   Gen Limit: gen of gen pull
-- statement:
--   The Gen Limit construction uses the gen of gen pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L309-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean#L309-L315

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {S : Scheme.{0}} (A : Over S)
variable [GrpObj A] (L : LB A.left)

theorem GlobalTheory.GenLimit.gen_of_gen_pull {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ A)
    (h : ∃ c : LB.Gen ((Out.translDiff A L x).pull (a ▷ A).left), c.IsGen) :
    ∃ c : LB.Gen (Out.translDiff A L (a ≫ x)), c.IsGen := by sorry
