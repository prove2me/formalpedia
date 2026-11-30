-- Prove2me | Theorems.hex_2d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_volume_zero_set_7d2e5139c24e
-- name    : P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_volume_zero_set_7d2e5139c24e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:03:04.141307+00:00
-- url     : https://prove2.me/theorems/2db73556-0053-4583-82ec-975d63882e9f
-- title:
--   P2 M Ground Theory Heights  Heights Discriminant Sheet Cover volume zero set 7d2e5139c24e: P2 M Ground Theory Heights  Heights Discriminant Sheet Cover volume zero set 7d2e5139c24e
-- statement:
--   The P2 M Ground Theory Heights  Heights Discriminant Sheet Cover volume zero set 7d2e5139c24e construction uses the P2 M Ground Theory Heights  Heights Discriminant Sheet Cover volume zero set 7d2e5139c24e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PDiscriminantSheetCover.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PDiscriminantSheetCover.lean#L16-L42

import Mathlib
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_8c.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMassFinite
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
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
open MvPolynomial MeasureTheory Matrix ComplexSets Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.DiscriminantSheetCover

theorem P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_volume_zero_set_7d2e5139c24e {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (hP : P ≠ 0) :
    volume {y : Fin d → ℂ | eval y P = 0} = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DiscriminantSheetCover».«volume_zero_set» := P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_volume_zero_set_7d2e5139c24e
