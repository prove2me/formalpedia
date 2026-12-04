-- Prove2me | Theorems.hex_22.hex_90.Thm_GlobalTheory_Points_continuous_spherePt
-- name    : GlobalTheory.Points.continuous_spherePt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:54.646333+00:00
-- url     : https://prove2.me/theorems/2290bc2b-7514-55f5-8f18-8ca4a4e5fa2c
-- title:
--   Points: continuous sphere Pt
-- statement:
--   The Points construction uses the continuous sphere Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L228-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsIsClosedEmbeddingOfAffine.lean#L228-L229

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.Points.continuous_spherePt (c : R →+* 𝕜) : Continuous (spherePt c N) := by sorry
