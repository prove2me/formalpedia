-- Prove2me | Theorems.hex_45.hex_0c.Thm_GlobalTheory_T_intersection_divisor_eq_selfIntersection_presented
-- name    : GlobalTheory.T.intersection_divisor_eq_selfIntersection_presented
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:34.656958+00:00
-- url     : https://prove2.me/theorems/450c3a4e-c124-536c-8937-302ef7805fd9
-- title:
--   T: intersection divisor eq self Intersection presented
-- statement:
--   The T construction uses the intersection divisor eq self Intersection presented property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionDivisorEqSelfIntersectionPresentedStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionDivisorEqSelfIntersectionPresentedStatement.lean#L13-L14

import Mathlib
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionDivisorEqSelfIntersectionPresented
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionDivisorEqSelfIntersectionPresentedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intersection_divisor_eq_selfIntersection_presented : ∀ (Y : Var ℂ) (Δ : Y.Dv) (L : LB Y.X) (r : L.ι → Y.Fnˣ), L.IsLB → Presents Δ L r → Y.inter (fun _ => Δ) = topSelfIntersection ℂ L Y.dim := by sorry
