-- Prove2me | solution 1 for LateralTheory.E.LCMapPf.lcSep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:16.183624+00:00
-- url     : https://prove2.me/submissions/927e78d1-8990-4ecf-b887-ef142f422d52

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
import Theorems.hex_a8.hex_9b.Thm_LateralTheory_E_LCMapPf_fibS_mem
import Theorems.hex_fd.hex_5a.Thm_LateralTheory_E_LCMapPf_isSheafT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCMapPf
namespace LateralTheory.E.LCMapPf
theorem _root_.solution : LCSep := by
  intro R _ F B _ Y φ a b h
  exact ((isSheafT F) _ (fibS_mem B φ)).isSeparatedFor.ext (fun V g hg => h V g hg.choose hg.choose_spec)
end LateralTheory.E.LCMapPf
