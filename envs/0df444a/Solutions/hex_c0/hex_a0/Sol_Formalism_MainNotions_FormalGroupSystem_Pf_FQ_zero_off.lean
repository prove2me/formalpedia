-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.FQ_zero_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:51.447481+00:00
-- url     : https://prove2.me/submissions/105304e3-a0e2-4f2f-8955-522d0ab3e24f

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Theorems.hex_62.hex_ad.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Int_zero_off
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {j : ℕ} {F : X.Fm j} (hF : F ∈ X.FQ j) (c : X.Lv.comp j) (L : (X.Pj j).Tup)
    (hL : ¬ (X.Pj j).IsLatTup L) : F c L = 0 := by
  unfold Sys.FQ at hF
  induction hF using Submodule.span_induction with
  | mem x hx => exact Int_zero_off X hx c L hL
  | zero => rfl
  | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, smul_zero]
end Formalism.MainNotions.FormalGroupSystem.Pf
