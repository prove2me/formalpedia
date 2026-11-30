-- Prove2me | solution 1 for Formalism.CL.CSharpG.dg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:58:44.279615+00:00
-- url     : https://prove2.me/submissions/c9a851a7-047f-449e-8b64-e523c88ac71e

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
theorem _root_.solution {D E : ℕ} {f g : PowerSeries ℚ_[p]} (hf : Dg p D f) (hg : Dg p E g) :
    Dg p (D + E) (f * g) := by
  intro b hb; rw [coeff_mul]
  apply Finset.sum_eq_zero; intro x hx; rw [HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : D < x.1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]
end Formalism.CL.CSharpG
