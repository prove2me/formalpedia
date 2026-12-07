-- Prove2me | Theorems.hex_3d.hex_d1.Thm_GlobalTheory_Published_Amb_mixOn_congr
-- name    : GlobalTheory.Published.Amb.mixOn_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:10.816418+00:00
-- url     : https://prove2.me/theorems/3dd1fbb4-e1f8-5bbd-9f89-3935d93d0e8b
-- title:
--   Amb: mix On congr
-- statement:
--   The Amb construction uses the mix On congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/Bridge.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/Bridge.lean#L32-L58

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

theorem GlobalTheory.Published.Amb.mixOn_congr [IsIntegral X] [IsLocallyNoetherian X] {p : X ⟶ Sp k} {D : ℕ} (hX : IsArithVar p D) {ι : Type}
    [Fintype ι] {M M' : HermLB p} {L L' : ι → HermLB p} (hM : M.Isometric M') (hL : ∀ j, (L j).Isometric (L' j))
    (H : MixOn p D ι M L) : MixOn p D ι M' L' := by sorry
