-- Prove2me | Theorems.hex_37.hex_e7.Thm_OAI_AtomicTriangular_FiniteCertificate_ordinary_sign_0_4_0_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.ordinary_sign_0_4_0_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T13:13:17.791711+00:00
-- url     : https://prove2.me/theorems/37e7b11f-9eb6-464d-b233-f31e97be0aab
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.ordinary_sign_0_4_0_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.ordinary_sign_0_4_0` of [lean/OAI/Analysis/Triangular/Signs/Signs04.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/Signs04.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma ordinary_sign_0_4_0_eu (e : Fin 8 → ℝ) (he : ParameterPolytope e)
--       {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
--       (3900/1000000:ℝ) < ordinarySignValue 0 4 0 e τ
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.ParameterPolytope` and `OAI.AtomicTriangular.Construction.ordinarySignValue` (definitions bundle `OAIQ334E011` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.Construction.near_negative_polynomial_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/Signs04.lean (declaration OAI.AtomicTriangular.FiniteCertificate.ordinary_sign_0_4_0)

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval
lemma ordinary_sign_0_4_0_eu (e : Fin 8 → ℝ) (he : ParameterPolytope e)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (3900/1000000:ℝ) < ordinarySignValue 0 4 0 e τ := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
