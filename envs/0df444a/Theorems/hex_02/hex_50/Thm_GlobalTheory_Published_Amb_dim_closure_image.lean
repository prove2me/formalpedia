-- Prove2me | Theorems.hex_02.hex_50.Thm_GlobalTheory_Published_Amb_dim_closure_image
-- name    : GlobalTheory.Published.Amb.dim_closure_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:26.191495+00:00
-- url     : https://prove2.me/theorems/025011f8-47a9-5dec-aafc-b470811a910f
-- title:
--   Amb: dim closure image
-- statement:
--   The Amb construction uses the dim closure image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/Bridge.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/Bridge.lean#L64-L74

import Mathlib
import Definitions.hex_1d.hex_23.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExtLBAmb
import Definitions.hex_83.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricGlue
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_cb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightsAndFormsOfIntersectionAndInductiveStatement
import Definitions.hex_5f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusOfFormMixedProjectionStatement
import Definitions.hex_fc.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_Bridge
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.Amb
variable {k : Type} [CommRing k] {X : Scheme.{0}}

theorem GlobalTheory.Published.Amb.dim_closure_image {P : Scheme.{0}} (i : X ⟶ P) [IsClosedImmersion i] (x : X) :
    topologicalKrullDim (closure ({i x} : Set P)) = topologicalKrullDim (closure ({x} : Set X)) := by sorry
