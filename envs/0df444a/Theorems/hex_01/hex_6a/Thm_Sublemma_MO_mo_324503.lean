-- Prove2me | Theorems.hex_01.hex_6a.Thm_Sublemma_MO_mo_324503
-- name    : Sublemma.MO.mo_324503
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:32.342226+00:00
-- url     : https://prove2.me/theorems/016af7bc-6af6-5fc2-b8f5-aadecb83e794
-- title:
--   SPP_n = TSPP_n * TSSCPP_{2n} for plane partition product formulas
-- statement:
--   # SPP_n = TSPP_n * TSSCPP_{2n} for plane partition product formulas
--
--   Question: with the product formulas (as written in the question)
--   SPP_n = prod_{i,j=1}^n (i+j+n-1)/(i+j+j-2),
--   TSPP_n = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+j-2),
--   TSSCPP_{2n} = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+i-1),
--   the asker knows an algebraic proof of SPP_n = TSPP_n * TSSCPP_{2n} and asks for a combinatorial
--   reason.
--
--   Formalized here: the identity of these three rational products for the finite range
--   1 <= n <= 6 (the general n is not formalized). The products are taken literally from the
--   question; the plane partition interpretation is not formalized.
--
--   Source: https://mathoverflow.net/questions/324503
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/324503

import Mathlib
import Definitions.hex_d1.hex_00.Def_Sublemma_Rem_mo_324503

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_324503 : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → SPP n = TSPP n * TSSCPP2 n := by sorry
end Sublemma.MO
