-- Prove2me | Theorems.hex_3a.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuousOn_zcomb_fsH_a8b8138798e9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuousOn_zcomb_fsH_a8b8138798e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:59.328986+00:00
-- url     : https://prove2.me/theorems/3a4465b4-e26d-5714-a3a5-d224698c2aa6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel continuous On zcomb fs H a8b8138798e9: P2 M Ground Theory Heights  Heights Hilbert Samuel continuous On zcomb fs H a8b8138798e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel continuous On zcomb fs H a8b8138798e9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel continuous On zcomb fs H a8b8138798e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKodairaSection.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKodairaSection.lean#L31-L36

import Mathlib
import Definitions.hex_ef.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaSection
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuousOn_zcomb_fsH_a8b8138798e9 {M : HermLine ι} (hM : IsSmoothHerm M) (k : ℤ) :
    ContinuousOn (HermLine.zcomb M (fsH ι) k (-1)).h {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«continuousOn_zcomb_fsH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuousOn_zcomb_fsH_a8b8138798e9
