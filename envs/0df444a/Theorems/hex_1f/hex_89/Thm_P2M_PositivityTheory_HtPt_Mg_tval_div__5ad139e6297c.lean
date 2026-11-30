-- Prove2me | Theorems.hex_1f.hex_89.Thm_P2M_PositivityTheory_HtPt_Mg_tval_div__5ad139e6297c
-- name    : P2M_PositivityTheory_HtPt_Mg_tval_div__5ad139e6297c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:41.90715+00:00
-- url     : https://prove2.me/theorems/1f89ec09-e791-5c8f-ba9b-11d56099c6d2
-- title:
--   P2 M Positivity Theory Ht Pt Mg tval div  5ad139e6297c: P2 M Positivity Theory Ht Pt Mg tval div  5ad139e6297c
-- statement:
--   The P2 M Positivity Theory Ht Pt Mg tval div  5ad139e6297c construction uses the P2 M Positivity Theory Ht Pt Mg tval div  5ad139e6297c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MgTate.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MgTate.lean#L58-L66

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_ef.hex_dd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MgLevel
import Definitions.hex_7d.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MgTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mg
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CommPairing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ}

theorem P2M_PositivityTheory_HtPt_Mg_tval_div__5ad139e6297c (hL : L.IsLB) {T : Over S} (hT : Function.Surjective (fst T A).left.appTop.hom)
    (θ θ' : ThetaGrp A L k T) (h : θ.pt = θ'.pt) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (x : T ⟶ A) (z : Z) (J)
    (hJ : Good L z J) :
    tval θ r z J * (tval θ' r z J)⁻¹ =
      tval θ (r ≫ (translT A x).left) z J * (tval θ' (r ≫ (translT A x).left) z J)⁻¹ := by sorry

alias «PositivityTheory».«HtPt».«Mg».«tval_div'» := P2M_PositivityTheory_HtPt_Mg_tval_div__5ad139e6297c
