-- Prove2me | Theorems.hex_2b.hex_03.Thm_OAI_LaughlinGap_RealOccupation_Certificate22_fibers_checked
-- name    : OAI.LaughlinGap.RealOccupation.Certificate22.fibers_checked
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T02:45:05.861765+00:00
-- url     : https://prove2.me/theorems/2b033bcd-5d6e-4a83-90bd-a4ca26ffd2b0
-- title:
--   OAI.LaughlinGap.RealOccupation.Certificate22.fibers_checked: intermediate lemma from OpenAI, Uniform Laughlin gap and stability under bounded scalar disorder (result family 269)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.LaughlinGap.thm_main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Uniform Laughlin gap and stability under bounded scalar disorder (result family 269)*, OpenAI Math Release, October 5, 2026, result family 269, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.LaughlinGap.RealOccupation.Certificate22.fibers_checked` of [lean/OAI/Analysis/LaughlinGap/Certificate22.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/LaughlinGap/Certificate22.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.LaughlinGap.RealOccupation.Certificate22`, with `open scoped BigOperators ComplexOrder`, `open Spin`):
--
--   ```lean
--   lemma fibers_checked : ∀ a : Fin 72, ∀ b : FourTerm 22,
--       (fourTermLabels (by omega : 22 ≤ 23) b).toFinset=keys a ↔ b ∈ fibers a
--   ```
--
--   **Definitions.** The statement is written with `OAI.LaughlinGap.RealOccupation.FourTerm` (definitions bundle `OAIQ030L000` of this split); `OAI.LaughlinGap.RealOccupation.Certificate22.keys` (definitions bundle `OAIQ030L011` of this split); `OAI.LaughlinGap.RealOccupation.fourTermLabels` (definitions bundle `OAIQ030L028` of this split); `OAI.LaughlinGap.RealOccupation.Certificate22.fibers` (definitions bundle `OAIQ030L032` of this split).
--
--   **Used by.** The proof of `OAI.LaughlinGap.RealOccupation.Certificate22.certificate` of this split imports it.
-- source:
--   OpenAI, Uniform Laughlin gap and stability under bounded scalar disorder (result family 269), OpenAI Math Release, October 5, 2026, https://github.com/openai/math (result family 269; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/LaughlinGap/Certificate22.lean (declaration OAI.LaughlinGap.RealOccupation.Certificate22.fibers_checked)

import Mathlib
import Definitions.hex_54.hex_e9.Def_OAIQ030L028
import Definitions.hex_37.hex_a4.Def_OAIQ030L032

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace LaughlinGap.RealOccupation
open scoped BigOperators ComplexOrder
open Spin
namespace Certificate22

lemma fibers_checked : ∀ a : Fin 72, ∀ b : FourTerm 22,
    (fourTermLabels (by omega : 22 ≤ 23) b).toFinset=keys a ↔ b ∈ fibers a := by
  sorry
end Certificate22
end LaughlinGap.RealOccupation

end

end OAI
end
