-- Prove2me | Theorems.hex_45.hex_38.Thm_GlobalTheory_CurveDegreesCompare_finrank_appTop_eq
-- name    : GlobalTheory.CurveDegreesCompare.finrank_appTop_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:31:12.357493+00:00
-- url     : https://prove2.me/theorems/4538def1-bfff-5772-a7e6-71bd1d9f627b
-- title:
--   Curve Degrees Compare: finrank app Top eq
-- statement:
--   The Curve Degrees Compare construction uses the finrank app Top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueDegreeOfIsOpenImmersion.lean#L63-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueDegreeOfIsOpenImmersion.lean#L63-L85

import Mathlib
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CurveDegreesCompare

theorem GlobalTheory.CurveDegreesCompare.finrank_appTop_eq {P T : Scheme.{0}} [IsIntegral P] [IsIntegral T] [IsAffine P]
    [IsAffine T] (g : P ⟶ T) (hg : g (genericPoint P) = genericPoint T) :
    g.appTop.hom.finrank (T.isoSpec.hom (genericPoint T)) = g.residueDegree (genericPoint P) := by sorry
