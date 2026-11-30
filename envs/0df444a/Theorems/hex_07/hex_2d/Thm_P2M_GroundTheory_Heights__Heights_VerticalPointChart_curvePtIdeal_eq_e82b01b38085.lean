-- Prove2me | Theorems.hex_07.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_curvePtIdeal_eq_e82b01b38085
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_curvePtIdeal_eq_e82b01b38085
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:38.186187+00:00
-- url     : https://prove2.me/theorems/072d4b62-0213-52df-a200-6719b165e496
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart curve Pt Ideal eq e82b01b38085: P2 M Ground Theory Heights  Heights Vertical Point Chart curve Pt Ideal eq e82b01b38085
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart curve Pt Ideal eq e82b01b38085 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart curve Pt Ideal eq e82b01b38085 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L174-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L174-L194

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_curvePtIdeal_eq_e82b01b38085 (y : (Σ _ : Unit, T) → K') {t : T} {W : Ideal (MRing (fun _ : Unit => T))}
    (hPW : mCoordIdeal y ≤ W) (hWp : W.IsPrime) (ht : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W)
    (hyt : y ⟨(), t⟩ ≠ 0) : curvePtIdeal y W = chartPrimeB y t W hyt := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«curvePtIdeal_eq» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_curvePtIdeal_eq_e82b01b38085
