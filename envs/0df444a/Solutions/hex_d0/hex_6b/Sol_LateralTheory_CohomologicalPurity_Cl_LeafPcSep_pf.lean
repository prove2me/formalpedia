-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafPcSep_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:46.263323+00:00
-- url     : https://prove2.me/submissions/1ed50225-8a97-4ed8-9323-7b2fcc151d77

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_46.hex_ce.Thm_LateralTheory_CohomologicalPurity_Cl_pc_bij
import Theorems.hex_06.hex_cb.Thm_LateralTheory_CohomologicalPurity_Cl_pc_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution : LeafPcSep := by
  intro q X U m i hS s hs
  apply hS s
  intro x hx
  obtain ⟨p, hxp, h0⟩ := hs x hx
  refine ⟨p.j.opensRange, hxp, ?_⟩
  apply (pc_bij p m i).1
  rw [← pc_res, h0, map_zero]
end LateralTheory.CohomologicalPurity.Cl
