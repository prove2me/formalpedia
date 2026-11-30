-- Prove2me | Theorems.hex_1a.hex_95.Thm_OAI_MUB6_Certificate_GramEntries_Block0_entryEval2_1_e
-- name    : OAI.MUB6.Certificate.GramEntries.Block0.entryEval2_1_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T09:10:43.434723+00:00
-- url     : https://prove2.me/theorems/1a95b21f-b1ca-4ece-b213-b2cf9b85be6e
-- title:
--   OAI.MUB6.Certificate.GramEntries.Block0.entryEval2_1_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.GramEntries.Block0.entryEval2_1` of [lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block0Row2.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block0Row2.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.GramEntries.Block0`, with `open GramRows GramNormalization GramPolynomial`, `open scoped BigOperators`):
--
--   ```lean
--   theorem entryEval2_1_e (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
--       Integer.Sparse.eval entry2_1 (GramNormalization.eval B) = GramFunctions.Block0.form2.mixedGram GramFunctions.Block0.form1 B
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.GramNormalization.Key` (definitions bundle `OAIQ106E002` of this split); `OAI.MUB6.Certificate.GramEntries.Block0.entry2_1` (definitions bundle `OAIQ106E013` of this split); `OAI.MUB6.Certificate.GramFunctions.LinearForm.mixedGram` (definitions bundle `OAIQ106E018` of this split); `OAI.MUB6.GramNormalization.eval` (definitions bundle `OAIQ106E151` of this split); `OAI.MUB6.Certificate.GramFunctions.Block0.form1` and `OAI.MUB6.Certificate.GramFunctions.Block0.form2` (definitions bundle `OAIQ106E196` of this split); `OAI.MUB6.Basis` and `OAI.MUB6.IsMUBFamily` (the published bundle `Def_MUBSix`).
--
--   **Used by.** The proofs of `OAI.MUB6.Certificate.GramEntries.Block0.entryEvalRow1_e` and `OAI.MUB6.Certificate.GramEntries.Block0.entryEvalRow2_e` of this split import it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/GramEntries/Block0Row2.lean (declaration OAI.MUB6.Certificate.GramEntries.Block0.entryEval2_1)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_8c.hex_79.Def_OAIQ106E013
import Definitions.hex_ec.hex_1f.Def_OAIQ106E018
import Definitions.hex_39.hex_08.Def_OAIQ106E151

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block0

open GramRows GramNormalization GramPolynomial
open scoped BigOperators

theorem entryEval2_1_e (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval entry2_1 (GramNormalization.eval B) = GramFunctions.Block0.form2.mixedGram GramFunctions.Block0.form1 B := by
  sorry

end MUB6.Certificate.GramEntries.Block0

end OAI
end
