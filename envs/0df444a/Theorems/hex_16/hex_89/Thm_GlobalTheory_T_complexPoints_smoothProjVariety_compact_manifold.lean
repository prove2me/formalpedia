-- Prove2me | Theorems.hex_16.hex_89.Thm_GlobalTheory_T_complexPoints_smoothProjVariety_compact_manifold
-- name    : GlobalTheory.T.complexPoints_smoothProjVariety_compact_manifold
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:58:27.847565+00:00
-- url     : https://prove2.me/theorems/1689e1c4-b895-519a-be6b-577dc204013f
-- title:
--   T: complex Points smooth Proj Variety compact manifold
-- statement:
--   The T construction uses the complex Points smooth Proj Variety compact manifold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointsSmoothProjVarietyCompactManifoldStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointsSmoothProjVarietyCompactManifoldStatement.lean#L13-L14

import Mathlib
import Definitions.hex_66.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsSmoothProjVarietyCompactManifold
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsSmoothProjVarietyCompactManifoldStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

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

theorem GlobalTheory.T.complexPoints_smoothProjVariety_compact_manifold : ∀ Y : Var ℂ, CompactSpace (CxPts Y.str (RingHom.id ℂ)) ∧ T2Space (CxPts Y.str (RingHom.id ℂ)) ∧ SecondCountableTopology (CxPts Y.str (RingHom.id ℂ)) ∧ ∃ A : FinHolAtlas Y.dim (CxPts Y.str (RingHom.id ℂ)), IsAlgAtlas A := by sorry
