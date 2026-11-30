-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_BddOnInner_proof_bd9bc93a40cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:53:05.231257+00:00
-- url     : https://prove2.me/submissions/dde22c1d-79a1-4f16-bcbd-b7f8b50bd509

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_7c.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBddOnInner
import Theorems.hex_27.hex_74.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_bdDom_compact_inner_2282d83a533e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace BddOnInner
theorem _root_.solution : BddOnInner.Statement := by
  intro X _ D A R j u hu
  obtain ⟨hK, hKD, hVK⟩ := bdDom_compact_inner R j
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hu.mono hKD)
  exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs] using hB y (hVK hy)⟩
end BddOnInner
end GroundTheory.Heights₂.Heights.AnalyticLimit
