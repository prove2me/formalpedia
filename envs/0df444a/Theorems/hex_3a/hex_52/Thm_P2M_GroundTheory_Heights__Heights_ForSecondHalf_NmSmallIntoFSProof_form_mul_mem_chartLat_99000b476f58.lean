-- Prove2me | Theorems.hex_3a.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_form_mul_mem_chartLat_99000b476f58
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_form_mul_mem_chartLat_99000b476f58
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:12.273193+00:00
-- url     : https://prove2.me/theorems/3a52f675-08d5-57fa-b29c-493634c54972
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof form mul mem chart Lat 99000b476f58: P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof form mul mem ch
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof form mul mem chart Lat 99000b476f58 construction uses the P2 M Ground Theory Heights  Heights For Second Half Nm Small Into FSProof form mul mem chart Lat 99000b476f58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PNmSmallIntoFS.lean#L26-L43

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_form_mul_mem_chartLat_99000b476f58 (y : (Σ k, ι k) → Ω) {n d : ℕ} {s : Ω} (hs : s ∈ chartLat y (fun _ => 1) n)
    {g : MRing ι} (hg : IsMultiHomog g (fun _ => d)) : aeval y g * s ∈ chartLat y (fun _ => 1) (n + d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NmSmallIntoFSProof».«form_mul_mem_chartLat» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_form_mul_mem_chartLat_99000b476f58
