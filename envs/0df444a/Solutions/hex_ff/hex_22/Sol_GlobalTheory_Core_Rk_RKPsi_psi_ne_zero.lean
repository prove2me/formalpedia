-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RKPsi.psi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:34.788836+00:00
-- url     : https://prove2.me/submissions/cbac0d11-44e1-4e8b-81fc-e911affe998b

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists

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
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace RKPsi
theorem _root_.solution (h : RKPsi D u) : Psi D u ≠ 0 := by
  intro h0
  unfold RKPsi at h
  rw [h0, LinearMap.range_zero, finrank_bot] at h
  omega
end RKPsi
end GlobalTheory.Core.Rk
