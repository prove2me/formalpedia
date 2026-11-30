-- Prove2me | Theorems.hex_3f.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_exists_coord_ne_zero_c68f037181a4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_exists_coord_ne_zero_c68f037181a4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:01:47.522999+00:00
-- url     : https://prove2.me/theorems/3f59171f-e0f5-5198-923f-6a7faeaa0a93
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum exists coord ne zero c68f037181a4: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum exists coord ne zero c68f03
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum exists coord ne zero c68f037181a4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Datum exists coord ne zero c68f037181a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockDatum.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockDatum.lean#L19-L25

import Mathlib
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_14.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockArith
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMetric
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_d6.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
import Definitions.hex_f9.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockDatum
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockDatum

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_exists_coord_ne_zero_c68f037181a4 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {d : ℕ} (hV : IsArithVar (mCoordIdeal y) d) (k : K) : ∃ i, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockDatum».«exists_coord_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockDatum_exists_coord_ne_zero_c68f037181a4
