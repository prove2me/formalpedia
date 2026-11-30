-- Prove2me | Theorems.hex_47.hex_7c.Thm_ZFC_sInter_empty
-- name    : ZFC.sInter_empty
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:10:38.893157+00:00
-- url     : https://prove2.me/theorems/477cbf1e-8298-5d5c-a987-a26007d4f4fa
-- title:
--   The intersection of the empty set
-- statement:
--   By convention the intersection of the empty set is empty: $\bigcap_0 \varnothing = \varnothing$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L462

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem sInter_empty : ⋂₀ (∅ : ZFC) = ∅ := by sorry

end ZFC
