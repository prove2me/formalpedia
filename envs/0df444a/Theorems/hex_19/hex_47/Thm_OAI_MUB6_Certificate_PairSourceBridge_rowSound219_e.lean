-- Prove2me | Theorems.hex_19.hex_47.Thm_OAI_MUB6_Certificate_PairSourceBridge_rowSound219_e
-- name    : OAI.MUB6.Certificate.PairSourceBridge.rowSound219_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-06T07:21:01.452879+00:00
-- url     : https://prove2.me/theorems/194754d3-a3c8-460e-97d5-b6f325b3ae60
-- title:
--   OAI.MUB6.Certificate.PairSourceBridge.rowSound219_e: intermediate lemma from OpenAI, The maximum number of mutually unbiased bases in dimension six
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MUB6.fourier_and_family_bound`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The maximum number of mutually unbiased bases in dimension six*, OpenAI Math Release, September 24, 2026, result family 266, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MUB6.Certificate.PairSourceBridge.rowSound219` of [lean/OAI/Analysis/MutuallyUnbiased/PairSources/Rows13.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/PairSources/Rows13.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MUB6.Certificate.PairSourceBridge`):
--
--   ```lean
--   theorem rowSound219_e {H : CMatrix} (hH : IsHadamard H) :
--       Integer.Sparse.eval (PairData.rows 219) (momentVector H) = 0
--   ```
--
--   **Definitions.** The statement is written with `OAI.MUB6.Certificate.Integer.Sparse.eval` (definitions bundle `OAIQ106E000` of this split); `OAI.MUB6.Certificate.PairData.rows` (definitions bundle `OAIQ106E140` of this split); `OAI.MUB6.Certificate.PairSourceBridge.momentVector` (definitions bundle `OAIQ106E149` of this split); `OAI.MUB6.CMatrix` and `OAI.MUB6.IsHadamard` (the published bundle `Def_MUBSix`).
--
--   **Used by.** The proof of `OAI.MUB6.Certificate.PairSourceBridge.allRowsSound_e` of this split imports it.
-- source:
--   OpenAI, The maximum number of mutually unbiased bases in dimension six, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 266; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/MutuallyUnbiased/PairSources/Rows13.lean (declaration OAI.MUB6.Certificate.PairSourceBridge.rowSound219)

import Mathlib
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_98.hex_6d.Def_OAIQ106E140
import Definitions.hex_bf.hex_3d.Def_OAIQ106E149

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSourceBridge

theorem rowSound219_e {H : CMatrix} (hH : IsHadamard H) :
    Integer.Sparse.eval (PairData.rows 219) (momentVector H) = 0 := by
  sorry

end MUB6.Certificate.PairSourceBridge

end OAI
end
