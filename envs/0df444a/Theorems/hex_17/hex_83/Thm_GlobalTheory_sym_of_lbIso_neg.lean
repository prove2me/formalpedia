-- Prove2me | Theorems.hex_17.hex_83.Thm_GlobalTheory_sym_of_lbIso_neg
-- name    : GlobalTheory.sym_of_lbIso_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:12:42.744125+00:00
-- url     : https://prove2.me/theorems/1783a19c-7c14-4368-aa37-15c7422a9bf8
-- title:
--   Global Theory: sym of lb Iso neg
-- statement:
--   The Global Theory construction uses the sym of lb Iso neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RelativeAmpleness/RelAmpleAndKTrivIff.lean#L74-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RelativeAmpleness/RelAmpleAndKTrivIff.lean#L74-L92

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory

theorem GlobalTheory.sym_of_lbIso_neg {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left}
    (h : LBIso L (L.pull (GrpObj.inv : A ⟶ A).left)) : Out.Sym A L := by sorry
