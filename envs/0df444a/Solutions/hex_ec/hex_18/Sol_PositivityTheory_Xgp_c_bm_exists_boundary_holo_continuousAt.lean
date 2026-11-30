-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_boundary.holo_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:22:01.184618+00:00
-- url     : https://prove2.me/submissions/3acae2f9-0a08-4042-8d86-05eaa86a655d

import Mathlib
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
import Theorems.hex_e2.hex_8f.Thm_PositivityTheory_Xgp_c_bm_exists_frames_continuousAt_of_holoOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
namespace PositivityTheory.Xgp.c_bm_exists_boundary
theorem _root_.solution {U : Set X} {f : X → ℂ} (hf : A.HoloOn U f) {x : X} (hx : x ∈ U) :
    ContinuousAt f x :=
  PositivityTheory.Xgp.c_bm_exists_frames.continuousAt_of_holoOn A hf hx
end PositivityTheory.Xgp.c_bm_exists_boundary
