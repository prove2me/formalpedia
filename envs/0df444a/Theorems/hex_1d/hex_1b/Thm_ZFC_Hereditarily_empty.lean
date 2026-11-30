-- Prove2me | Theorems.hex_1d.hex_1b.Thm_ZFC_Hereditarily_empty
-- name    : ZFC.Hereditarily.empty
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T00:28:54.806751+00:00
-- url     : https://prove2.me/theorems/1d1b713c-9620-5cde-9480-212a5a93b771
-- title:
--   Hereditary properties hold for $\varnothing$
-- statement:
--   If $x$ is hereditarily $p$ (i.e. $p$ holds of $x$ and of every set in the transitive closure of $x$), then $p$ holds of the empty set: $\mathrm{Hereditarily}\ p\ x \to p\ \varnothing$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L748

import Definitions.hex_d1.hex_e0.Def_ZFC_hereditary

universe u

variable {p : ZFC.{u} → Prop} {x : ZFC.{u}}

namespace ZFC

theorem Hereditarily.empty : Hereditarily p x → p ∅ := by sorry

end ZFC
