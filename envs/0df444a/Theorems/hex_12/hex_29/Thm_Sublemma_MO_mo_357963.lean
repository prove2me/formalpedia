-- Prove2me | Theorems.hex_12.hex_29.Thm_Sublemma_MO_mo_357963
-- name    : Sublemma.MO.mo_357963
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:51.314322+00:00
-- url     : https://prove2.me/theorems/12297bc7-11c3-591e-a89a-017bd9c93a3f
-- title:
--   The primeness-measuring function delta(n): small values and the mod 4 observation
-- statement:
--   # The primeness-measuring function delta(n): small values and the mod 4 observation
--
--   For `n ∈ ℕ` let `δ(n)` be the number of pairs `(a, b)` with `1 < a < n`, `1 < b < n` and
--   `n ∣ a b`. The question states that iterating `δ` gives `D(6) = [6, 4, 1, 0, 0, ...]` and
--   `D(12) = [12, 17, 0, 0, ...]`, and observes that `δ(n) ≡ 1 (mod 4)` exactly when `4 ∣ n`, and
--   `δ(n) ≡ 0 (mod 4)` otherwise. This file formalizes the explicit values `δ(6) = 4`, `δ(4) = 1`,
--   `δ(1) = 0`, `δ(12) = 17`, `δ(17) = 0` and the mod 4 observation for `1 ≤ n ≤ 60`. The two
--   open questions about the asymptotics of `D(n)` and the mod 4 observation for all `n` are not
--   formalized.
--
--   Source: https://mathoverflow.net/questions/357963
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/357963

import Mathlib
import Definitions.hex_a9.hex_28.Def_Sublemma_Rem_mo_357963

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_357963 : delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 60 → delta n % 4 = (if 4 ∣ n then 1 else 0) := by sorry
end Sublemma.MO
