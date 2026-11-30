-- Prove2me | Theorems.hex_25.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_dim_add_one_le_of_lt_9919cb5308c5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_dim_add_one_le_of_lt_9919cb5308c5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:07.745931+00:00
-- url     : https://prove2.me/theorems/253747e5-6a23-506a-83bf-18451cd52619
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel dim add one le of lt 9919cb5308c5: P2 M Ground Theory Heights  Heights Hilbert Samuel dim add one le of lt 9919cb5308c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel dim add one le of lt 9919cb5308c5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel dim add one le of lt 9919cb5308c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L85-L92

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_dim_add_one_le_of_lt_9919cb5308c5 {R : Type*} [CommRing R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (h : q < p) : ringKrullDim (R ⧸ p) + 1 ≤ ringKrullDim (R ⧸ q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«dim_add_one_le_of_lt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_dim_add_one_le_of_lt_9919cb5308c5
