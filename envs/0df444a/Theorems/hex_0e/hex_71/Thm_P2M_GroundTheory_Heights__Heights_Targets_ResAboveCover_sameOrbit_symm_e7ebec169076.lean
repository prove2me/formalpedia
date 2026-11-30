-- Prove2me | Theorems.hex_0e.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_symm_e7ebec169076
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_symm_e7ebec169076
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:15.151657+00:00
-- url     : https://prove2.me/theorems/0e7119a9-902b-589e-9b68-3bd659765eb5
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit symm e7ebec169076: P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit symm e7ebec169076
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit symm e7ebec169076 construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover same Orbit symm e7ebec169076 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L16-L19

import Mathlib
import Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Topology Filter ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_symm_e7ebec169076 {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') : SameOrbit z' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«sameOrbit_symm» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_symm_e7ebec169076
