-- Prove2me | solution 1 for Formalism.CL.CSharpG.LL_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:21.243356+00:00
-- url     : https://prove2.me/submissions/0c6113ef-335b-41a8-9709-ed420be9a79d

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_0d.hex_4f.Thm_Formalism_CL_CSharpG_hfacts
import Theorems.hex_33.hex_1d.Thm_Formalism_CL_CSharpG_level
import Theorems.hex_37.hex_c7.Thm_Formalism_CL_CSharpG_TT_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g : ℕ) : Dg p (p ^ (g + 1) - 1) (hh p g - TT p g) := by
  have H := hfacts (level (p := p) g)
  intro b hb
  rw [map_sub, TT_coeff]
  by_cases h : b = p ^ (g + 1)
  · rw [h, H.top, if_pos rfl, sub_self]
  · have hN0 : 0 < p ^ (g + 1) := pow_pos hp.out.pos _
    rw [H.dg b (by omega), if_neg h, sub_zero]
end Formalism.CL.CSharpG
