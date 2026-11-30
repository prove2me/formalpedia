-- Prove2me | solution 1 for Formalism.CL.CSharpG.dg_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:41:50.095481+00:00
-- url     : https://prove2.me/submissions/b8073c93-e6d4-47e8-aef1-476204368a7b

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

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
theorem _root_.solution {D : ℕ} {a : ℚ_[p]} {f : PowerSeries ℚ_[p]} (hf : Dg p D f) :
    Dg p D (C a * f) := by
  intro b hb; rw [coeff_C_mul, hf b hb, mul_zero]
end Formalism.CL.CSharpG
