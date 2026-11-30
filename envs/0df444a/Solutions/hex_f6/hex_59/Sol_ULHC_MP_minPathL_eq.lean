-- Prove2me | solution 1 for ULHC.MP.minPathL_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:53:36.645058+00:00
-- url     : https://prove2.me/submissions/35fd4644-8f91-47b7-8caf-1d415db54754

import Mathlib
import Definitions.hex_52.hex_c9.Def_ULHC_MinPath

set_option autoImplicit true
open ULHC ULHC.MP
variable {α : Type}
variable [DecidableEq α]
variable (NL : List α) (src mid tgt : α → Bool) (edge : α → α → Bool) (w : α → ℕ)
namespace ULHC.MP
theorem _root_.solution :
    minPathL NL src mid tgt edge w = (amin (srcF NL src mid tgt edge w) NL).map Prod.snd :=
  rfl
end ULHC.MP
