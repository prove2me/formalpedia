-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SameHost.exists_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:29:15.380597+00:00
-- url     : https://prove2.me/submissions/98097e0b-d2b2-48a4-969d-d309890f0aef

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
namespace SameHost
theorem _root_.solution {D D' : D7} (h : SameHost D D') (t : D.host.TT) :
    ∃ t' : D'.host.TT, (t : D.R.A).val = (t' : D'.R.A).val := by
  have hm : (t : D.R.A).val ∈ D'.host.TT.image Formalism.HC.Frame.A.val := h.TT_eq ▸ Finset.mem_image_of_mem _ t.2
  obtain ⟨s, hs, e⟩ := Finset.mem_image.1 hm
  exact ⟨⟨s, hs⟩, e.symm⟩
end SameHost
end GlobalTheory.Core.Rk
