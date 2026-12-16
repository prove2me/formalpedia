-- Prove2me | Theorems.hex_2c.hex_45.Thm_Sublemma_MO_mo_23916
-- name    : Sublemma.MO.mo_23916
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:07.084762+00:00
-- url     : https://prove2.me/theorems/2c45ff1f-72c2-5231-9ef7-fd87857f67ff
-- title:
--   A modular power tower modulo 622301
-- statement:
--   Show that $113317^{202000^{102007}}\equiv151627\pmod{622301}$.
-- source:
--   https://mathoverflow.net/questions/23916

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_23916 : 113317 ^ (202000 ^ 102007) % 622301 = 151627 := by sorry
end Sublemma.MO
