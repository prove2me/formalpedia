-- Prove2me | Theorems.hex_06.hex_7e.Thm_PaperI_Split_weak_cover_duality
-- name    : PaperI.Split.weak_cover_duality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:16.44768+00:00
-- url     : https://prove2.me/theorems/067e1846-d874-4aa1-9546-d6d936947b8a
-- title:
--   Split: weak cover duality
-- statement:
--   **Weak LP duality** for the cover LP `McovObj`: any dual-feasible `(y,w) ≥ 0` lower-bounds
--       it. Citation-free (weak duality + Fubini + `z ≤ 1`).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L455-L504
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L455-L504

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

theorem PaperI.Split.weak_cover_duality (c : CliqueEdge G → ℝ)
    (y : CliqueTri G → ℝ) (w : CliqueEdge G → ℝ)
    (hy : ∀ t, 0 ≤ y t) (hw : ∀ e, 0 ≤ w e)
    (hdf : ∀ e : CliqueEdge G,
        (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)), y t)
          ≤ c e + w e) :
    (∑ t, y t) - (∑ e, w e) ≤ McovObj G c := by sorry
