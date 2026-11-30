-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RKPsi.psiRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:57:46.409303+00:00
-- url     : https://prove2.me/submissions/b4a5dc92-0759-4f88-a6bc-f73b2ca2b043

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Theorems.hex_ff.hex_22.Thm_GlobalTheory_Core_Rk_RKPsi_psi_ne_zero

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
theorem _root_.solution (h : RKPsi D u) : PsiRat D u := by
  by_contra h'
  exact RKPsi.psi_ne_zero D u h (dif_neg h')
end RKPsi
end GlobalTheory.Core.Rk
