-- Prove2me | Theorems.hex_18.hex_49.Thm_Sublemma_MO_mo_390413
-- name    : Sublemma.MO.mo_390413
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:54.243772+00:00
-- url     : https://prove2.me/theorems/1849908f-b79a-5b30-976d-af46e6d330e2
-- title:
--   The number of pairings of `1, ..., 2m` with pairwise distinct differences is odd
-- statement:
--   # The number of pairings of `1, ..., 2m` with pairwise distinct differences is odd
--   The question considers `T(2m)`, the number of ways to split `{1, 2, ..., 2m}` into `m` pairs such
--   that no two pairs `(a, b)` and `(c, d)` satisfy `|a - b| = |c - d|`, and observes that `T(2m)` is
--   odd: reflecting every element `a ↦ 2m + 1 - a` is an involution on these pairings whose only fixed
--   point is `{(1, 2m), (2, 2m - 1), ..., (m, m + 1)}`. This file formalizes exactly that stated
--   claim: for every `m`, the number of sets `M` of unordered pairs of distinct elements of
--   `Fin (2 * m)` such that every element lies in exactly one pair of `M` and distinct pairs of `M`
--   have distinct differences `|a - b|`, is odd. It does not compute `T(2m)`.
--
--   Source: https://mathoverflow.net/questions/390413
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/390413

import Mathlib
import Definitions.hex_dc.hex_a9.Def_Sublemma_Rem_mo_390413

set_option autoImplicit false

open Problem
open Classical

namespace Sublemma.MO
theorem mo_390413 : ∀ m : ℕ, Odd (T m) := by sorry
end Sublemma.MO
