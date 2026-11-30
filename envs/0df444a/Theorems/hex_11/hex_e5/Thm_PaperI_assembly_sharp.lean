-- Prove2me | Theorems.hex_11.hex_e5.Thm_PaperI_assembly_sharp
-- name    : PaperI.assembly_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:42.083575+00:00
-- url     : https://prove2.me/theorems/11e50e75-9968-5038-8678-2e240bc0f5e6
-- title:
--   Paper I: assembly sharp
-- statement:
--   The sharp assembly arithmetic. The side hypothesis `1 ≤ b₁ → 1 ≤ p` is forced by the
--   model (a degree-one independent vertex has its neighbour in `K`). Over `ℝ` with only
--   `b₁ ≥ 0` the inequality is false, so `b₁` must be a natural.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L30-L44
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L30-L44

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators

theorem PaperI.assembly_sharp (p q b i : ℕ) (hside : 1 ≤ b → 1 ≤ p) :
    ((p : ℝ) + q) ^ 2 / 6 + (p : ℝ) / 2 + (b : ℝ)
      ≤ ((p : ℝ) + q + b + i) ^ 2 / 6 + ((p : ℝ) + q + b + i) / 2 := by sorry
