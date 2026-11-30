-- Prove2me | Theorems.hex_1d.hex_21.Thm_PaperI_Split_mr_eq
-- name    : PaperI.Split.mr_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:27.556773+00:00
-- url     : https://prove2.me/theorems/1d215dbd-6dc5-45f9-8e90-ed22f1957b0e
-- title:
--   Split: mr eq
-- statement:
--   **(pasos 2–4, DELICATE)** substitution core: `M_r = Mcov − Σ_{e∈H}(1−κ_e)`. Capping `x ≤ 1`
--       (per-triangle case split, `r_e ≥ 0`) + bijections `y=1−x`, `z=1−y` (→ P_p) + drop of H
--       (uses `1−κ ≤ 0` on H). Preservation of an LP optimum under an affine bijection.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1126-L1127
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1126-L1127

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.mr_eq : G.Mr = G.Mcov - ∑ e ∈ Hi G, (1 - kappa G e) := by sorry
