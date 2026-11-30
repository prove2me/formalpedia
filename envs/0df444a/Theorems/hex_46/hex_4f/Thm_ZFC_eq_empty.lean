-- Prove2me | Theorems.hex_46.hex_4f.Thm_ZFC_eq_empty
-- name    : ZFC.eq_empty
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:29:54.441255+00:00
-- url     : https://prove2.me/theorems/464f9858-265f-5a4a-9f4c-724d4b6deb0b
-- title:
--   Characterization of the empty set
-- statement:
--   A ZFC set $x$ is empty if and only if no ZFC set is a member of it: $x = \varnothing \leftrightarrow \forall y,\ y \notin x$ (extensionality).
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L256

import Definitions.hex_67.hex_81.Def_ZFC_core

universe u

namespace ZFC

theorem eq_empty (x : ZFC.{u}) : x = ∅ ↔ ∀ y : ZFC.{u}, y ∉ x := by sorry

end ZFC
