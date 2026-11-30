-- Prove2me | Theorems.hex_24.hex_c4.Thm_PaperI_Split_wcom_sum_split
-- name    : PaperI.Split.wcom_sum_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:36.672203+00:00
-- url     : https://prove2.me/theorems/24c405c1-7ed1-550d-b945-f52650cedaea
-- title:
--   Split: wcom sum split
-- statement:
--   Sum split: `Σ w_com = Σ w₂ + |w₁|`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1282-L1285
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1282-L1285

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

theorem PaperI.Split.wcom_sum_split (w2 : CliqueTri G → ℝ) :
    (∑ T, wcom G w2 T) = (∑ t, w2 t) + (∑ T, w1 G T) := by sorry
