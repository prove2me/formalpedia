-- Prove2me | Theorems.hex_2d.hex_97.Thm_Sublemma_OEIS_oeis_a029766
-- name    : Sublemma.OEIS.oeis_a029766
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:31.613693+00:00
-- url     : https://prove2.me/theorems/2d978402-c462-545d-9a9c-10c3475c1fe6
-- title:
--   Sublemma.OEIS.oeis_a029766
-- statement:
--   Sublemma.OEIS.oeis_a029766
-- source:
--   https://oeis.org/A029766

import Mathlib
import Definitions.hex_ca.hex_5a.Def_Sublemma_Rem_oeis_A029766

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a029766 : ∀ n : ℕ, 0 < n →
    Nat.card (UnaryBinary n) = n.factorial * a040039 (n-1) := by sorry
end Sublemma.OEIS
