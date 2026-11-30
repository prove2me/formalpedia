-- Prove2me | solution 1 for Formalism.CL.CSharpG.top_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:50:27.68544+00:00
-- url     : https://prove2.me/submissions/97159f58-7848-40de-a3c4-e8215cd17fc2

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
    coeff (D + E) (f * g) = coeff D f * coeff E g := by
  rw [coeff_mul, Finset.sum_eq_single (D, E)]
  · intro x hx hne; rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [hf _ h1, zero_mul]
    · by_cases h2 : E < x.2
      · rw [hg _ h2, mul_zero]
      · exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (rfl : D + E = D + E)) h
end Formalism.CL.CSharpG
