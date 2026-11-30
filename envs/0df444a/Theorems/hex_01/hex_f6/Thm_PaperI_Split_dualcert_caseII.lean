-- Prove2me | Theorems.hex_01.hex_f6.Thm_PaperI_Split_dualcert_caseII
-- name    : PaperI.Split.dualcert_caseII
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:33.623137+00:00
-- url     : https://prove2.me/theorems/01f6e261-1259-4d02-abf5-c51153253087
-- title:
--   Split: dualcert case II
-- statement:
--   The Split construction uses the dualcert case II property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L699-L709
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L699-L709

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

theorem PaperI.Split.dualcert_caseII (p s q : ℝ) (hs : 2 ≤ s) (hsp : s ≤ p) (hp : 3 ≤ p) (hq : 0 ≤ q)
    (H : (s-1)*(s-2) ≤ q*(p-2)) (hb : p = s ∨ s + 1 ≤ p) :
    ((2*p^2 - 2*p*q - q^2)/12) - p/2
      ≤ (1/(p-2)) * ((p*(p-1)*(p-2) - s*(s-1)*(s-2))/6)
          - ((p-s)/(p-2) - (1 - q/(s-1))) * (s*(s-1)/2) := by sorry
