-- Prove2me | Theorems.hex_01.hex_23.Thm_P2M_GlobalTheory_Poinc_Sep_Coef_prod_fam_B_zero_23e7bc963136
-- name    : P2M_GlobalTheory_Poinc_Sep_Coef_prod_fam_B_zero_23e7bc963136
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:12:31.79749+00:00
-- url     : https://prove2.me/theorems/01239dae-bfaf-54a5-8409-c5925f68dd35
-- title:
--   P2 M Global Theory Poinc Sep Coef prod fam B zero 23e7bc963136: P2 M Global Theory Poinc Sep Coef prod fam B zero 23e7bc963136
-- statement:
--   The P2 M Global Theory Poinc Sep Coef prod fam B zero 23e7bc963136 construction uses the P2 M Global Theory Poinc Sep Coef prod fam B zero 23e7bc963136 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionNe.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionNe.lean#L56-L60

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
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
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁] (D : DegPre V₁)

theorem P2M_GlobalTheory_Poinc_Sep_Coef_prod_fam_B_zero_23e7bc963136 {T : Over (Sp V₁)} (y : T ⟶ D.P.A) {U : Type} [CommGroup U] (h : (T.left ⟶ D.P.A.left) → U) :
    ∏ k, h (y.left ≫ D.famφB 0 k) ^ DegPre.famε 1 k = h y.left := by sorry

alias «GlobalTheory».«Poinc».«Sep».«Coef».«prod_famφB_zero» := P2M_GlobalTheory_Poinc_Sep_Coef_prod_fam_B_zero_23e7bc963136
