-- Prove2me | Theorems.hex_05.hex_04.Thm_ZFC_omega_zero
-- name    : ZFC.omega_zero
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:57:14.007049+00:00
-- url     : https://prove2.me/theorems/0504d9d5-fad4-5284-8319-d390ab4b3f8b
-- title:
--   The empty set is in $\omega$
-- statement:
--   The empty set is a member of $\omega$, the first infinite von Neumann ordinal: $\varnothing \in \omega$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L344

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega

universe u

namespace ZFC

theorem omega_zero : ∅ ∈ omega := by sorry

end ZFC
