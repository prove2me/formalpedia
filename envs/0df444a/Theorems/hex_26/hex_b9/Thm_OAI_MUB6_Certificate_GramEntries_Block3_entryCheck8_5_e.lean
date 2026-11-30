-- Prove2me | Theorems.hex_26.hex_b9.Thm_OAI_MUB6_Certificate_GramEntries_Block3_entryCheck8_5_e
-- name    : OAI.MUB6.Certificate.GramEntries.Block3.entryCheck8_5_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T13:08:12.310314+00:00
-- url     : https://prove2.me/theorems/26b99110-5893-491c-b452-fb715f2943a2
-- title:
--   OAI.MUB6.Certificate.GramEntries.Block3.entryCheck8_5_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.GramEntries.Block3.entryCheck8_5` of [lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block3Row8.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block3Row8.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.GramEntries.Block3`, with `open GramRows GramNormalization GramPolynomial`, `open scoped BigOperators`):
--
--   ```lean
--   theorem entryCheck8_5_e : entry8_5 =
--       Integer.Sparse.collectLevels keyLess GramFunctions.Block3.form8.size
--         (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block3.form8.terms k).coefficient) (rows8_5 k))
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse` and `OAI.MUB6.Certificate.Integer.Sparse.scale` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.GramNormalization.Key` and `OAI.MUB6.Certificate.GramPolynomial.keyLess` (definitions bundle `OAIQ106E002` of this split); `OAI.MUB6.Certificate.GramFunctions.TaggedTerm` and `OAI.MUB6.Certificate.Integer.Sparse.collectLevels` (definitions bundle `OAIQ106E010` of this split); `OAI.MUB6.Certificate.GramFunctions.Block3.form8` (definitions bundle `OAIQ106E018` of this split); `OAI.MUB6.Certificate.GramEntries.Block3.entry8_5` (definitions bundle `OAIQ106E025` of this split); `OAI.MUB6.Certificate.GramEntries.Block3.rows8_5` (definitions bundle `OAIQ106E034` of this split); `OAI.MUB6.Certificate.GramFunctions.LinearForm` (definitions bundle `OAIQ106E196` of this split).
--
--   **Used by.** The proof of `OAI.MUB6.Certificate.GramEntries.Block3.entryEval8_5_e` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block3Row8.lean (declaration OAI.MUB6.Certificate.GramEntries.Block3.entryCheck8_5)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_2e.hex_3f.Def_OAIQ106E025
import Definitions.hex_1a.hex_6c.Def_OAIQ106E034

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block3

open GramRows GramNormalization GramPolynomial
open scoped BigOperators

theorem entryCheck8_5_e : entry8_5 =
    Integer.Sparse.collectLevels keyLess GramFunctions.Block3.form8.size
      (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block3.form8.terms k).coefficient) (rows8_5 k)) := by
  sorry

end MUB6.Certificate.GramEntries.Block3

end OAI
end
