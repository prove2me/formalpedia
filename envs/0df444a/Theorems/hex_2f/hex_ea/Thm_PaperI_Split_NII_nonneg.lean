-- Prove2me | Theorems.hex_2f.hex_ea.Thm_PaperI_Split_NII_nonneg
-- name    : PaperI.Split.NII_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:28.00008+00:00
-- url     : https://prove2.me/theorems/2fea1820-9052-5388-9566-d9509ae2d6c4
-- title:
--   Split: NII nonneg
-- statement:
--   The Split construction uses the NII nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L670-L683
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L670-L683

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

theorem PaperI.Split.NII_nonneg (p s q : ℝ) (hs : 2 ≤ s) (hsp : s ≤ p) (hq : 0 ≤ q)
    (H : (s-1)*(s-2) ≤ q*(p-2)) (hb : p = s ∨ s + 1 ≤ p) :
    0 ≤ 2*p^2*q + 4*p^2 + p*q^2 - 6*p*q*s - 4*p*q - 8*p - 2*q^2 + 12*q*s
          + 4*s^3 - 12*s^2 + 8*s := by sorry
