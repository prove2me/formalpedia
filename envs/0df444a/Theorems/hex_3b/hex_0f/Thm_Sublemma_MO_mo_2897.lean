-- Prove2me | Theorems.hex_3b.hex_0f.Thm_Sublemma_MO_mo_2897
-- name    : Sublemma.MO.mo_2897
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:32.111564+00:00
-- url     : https://prove2.me/theorems/3b0f7ee3-cb37-510b-ac6d-b12d065a34f4
-- title:
--   Constant Heisenberg overlap in dimension two
-- statement:
--   # Constant Heisenberg overlap in dimension two
--
--   Source: https://mathoverflow.net/questions/2897
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   This is the d = 2 case. The three expressions are the overlaps with
--   shift, phase, and shift followed by phase. The squared moduli are 1/3.
-- source:
--   https://mathoverflow.net/questions/2897

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_2897 :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      Complex.normSq (star a*b + star b*a) = 1/3 ∧
      Complex.normSq (star a*a - star b*b) = 1/3 ∧
      Complex.normSq (star a*b - star b*a) = 1/3 := by sorry
end Sublemma.MO
