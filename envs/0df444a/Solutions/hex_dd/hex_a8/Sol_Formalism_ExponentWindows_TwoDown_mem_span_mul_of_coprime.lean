-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.mem_span_mul_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:43:50.377942+00:00
-- url     : https://prove2.me/submissions/1b47f3c2-1c22-421d-8400-dee31344afa1

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)
variable [IsDomain O]
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution {f g z : PowerSeries O} (hc : CoprimeRat ϖ f g)
    (hs : SatSpan ϖ (f * g)) (hf : z ∈ Ideal.span {f}) (hg : z ∈ Ideal.span {g}) :
    z ∈ Ideal.span {f * g} := by
  obtain ⟨N, a, a', e⟩ := hc
  obtain ⟨z₁, h1⟩ := Ideal.mem_span_singleton'.mp hf
  obtain ⟨z₂, h2⟩ := Ideal.mem_span_singleton'.mp hg
  apply hs N
  rw [← e]
  refine Ideal.mem_span_singleton'.mpr ⟨a * z₂ + a' * z₁, ?_⟩
  linear_combination (a * f) * h2 + (a' * g) * h1
end Formalism.ExponentWindows.TwoDown
