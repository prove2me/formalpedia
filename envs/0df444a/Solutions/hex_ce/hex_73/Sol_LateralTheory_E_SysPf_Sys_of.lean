-- Prove2me | solution 1 for LateralTheory.E.SysPf.Sys_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:57.48025+00:00
-- url     : https://prove2.me/submissions/3d38ed07-47cf-4f7b-b2cb-065853a898d2

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_ea.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_SysOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.SysPf
namespace LateralTheory.E.SysPf
theorem _root_.solution (hH : HasLim) (hN : NbIso) : Sys := by
  intro P _ _ W _ w hW y
  obtain ⟨q, J, _, _, D, ι, h1, h2, h3⟩ := hN W w hW y
  obtain ⟨c, ⟨hc⟩⟩ := hH D (fun f => (h2 f).2)
  exact ⟨q, J, inferInstance, inferInstance, D, c, ι, ⟨⟨hc⟩, h1, fun f => h2 f⟩, h3 c hc⟩
end LateralTheory.E.SysPf
