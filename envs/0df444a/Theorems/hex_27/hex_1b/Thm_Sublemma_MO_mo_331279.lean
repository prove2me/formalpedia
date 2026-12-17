-- Prove2me | Theorems.hex_27.hex_1b.Thm_Sublemma_MO_mo_331279
-- name    : Sublemma.MO.mo_331279
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:33.256489+00:00
-- url     : https://prove2.me/theorems/271b89cb-232d-5fb4-ac47-2fb9bf1b1ccd
-- title:
--   Determinant formula for the number of lattice paths below a given path
-- statement:
--   # Determinant formula for the number of lattice paths below a given path
--
--   A north-east lattice path from `(0,0)` to `(k, a)` is identified with a sequence
--   `0 ≤ λ₁ ≤ ... ≤ λ_k ≤ a` of step heights. The question recalls the well-known formula
--   `ℓ(v) = det_{1 ≤ i,j ≤ k} (binom(λ_i + 1, j - i + 1))` for the number `ℓ(v)` of NE-paths from
--   `(0,0)` to `(k,a)` below `v` (binomials with negative lower index are `0`), and then asks which
--   shape minimizes `ℓ(v)` for a fixed sum.
--
--   This statement formalizes only the recalled determinant formula, and only for the finitely many
--   cases `1 ≤ k ≤ 4`, `a ≤ 3` (all monotone height sequences `λ`): the number of height sequences
--   `μ` with `μ₁ ≤ ... ≤ μ_k ≤ a` and `μ_i ≤ λ_i` for all `i` (paths weakly below `v`) equals the
--   determinant. The minimization question is not formalized.
--
--   Source: https://mathoverflow.net/questions/331279
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/331279

import Mathlib
import Definitions.hex_da.hex_d5.Def_Sublemma_Rem_mo_331279

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_331279 : ∀ k ∈ Finset.Icc 1 4, ∀ a ∈ Finset.range 4, Formula k a := by sorry
end Sublemma.MO
