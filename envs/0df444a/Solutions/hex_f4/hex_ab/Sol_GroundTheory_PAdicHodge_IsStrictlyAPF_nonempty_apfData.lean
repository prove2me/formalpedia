-- Prove2me | solution 1 for GroundTheory.PAdicHodge.IsStrictlyAPF.nonempty_apfData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:31.628377+00:00
-- url     : https://prove2.me/submissions/ecf4e479-c842-4321-8572-c0c9784684fd

import Mathlib
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_61.hex_6f.Def_GroundTheory_PAdicHodge_FieldOfNormsLocal
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
variable {L : IntermediateField K Ω} [IsGalois K L]
namespace GroundTheory.PAdicHodge
namespace IsStrictlyAPF
theorem _root_.solution (h : IsStrictlyAPF K Ω L) : Nonempty (APFData L) := by
  obtain ⟨hapf, c, hc, hev⟩ := h
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hev
  exact ⟨⟨hapf, c, hc, max U 1, le_max_right _ _, fun u hu ↦ hU u ((le_max_left _ _).trans hu)⟩⟩
end IsStrictlyAPF
end GroundTheory.PAdicHodge
