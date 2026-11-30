-- Prove2me | Theorems.hex_17.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_segre_0e1d3364c6a4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_segre_0e1d3364c6a4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:32:57.740121+00:00
-- url     : https://prove2.me/theorems/178f4480-df2c-5b07-b4a7-82d4d6cce011
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over segre 0e1d3364c6a4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over segre
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over segre 0e1d3364c6a4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over segre 0e1d3364c6a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L40-L56

import Mathlib
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
import Definitions.hex_c2.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreCoordNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
variable (R : Type) [CommRing R] [Algebra R Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_segre_0e1d3364c6a4 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    chartRingOver R y c = chartRingOver R (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (segreCoord y)) (fun _ => c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRingOver_segre» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_segre_0e1d3364c6a4
