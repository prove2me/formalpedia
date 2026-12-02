-- Prove2me | Theorems.hex_09.hex_18.Thm_APFPaper5_K1_Foundation_overlap_billed_once
-- name    : APFPaper5.K1.Foundation.overlap_billed_once
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T22:28:16.958796+00:00
-- url     : https://prove2.me/theorems/0918828c-b5a0-50b7-84bf-a3afa8ef5689
-- title:
--   Overlap billed once
-- statement:
--   For nonnegative real record weights and finite record sets K,L, the sum on their union is at most the sum on K plus the sum on L. This is finite weighted-set accounting, not a theorem that arbitrary joint protocol costs are subadditive.
-- source:
--   Sib v44 Theorems/Thm_APFB06_overlapping_families.lean:89

import Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput
import Definitions.hex_da.hex_89.Def_APFB06_ExtensionalJoint
import Theorems.hex_8c.hex_73.Thm_APFPaper5_K1_bill_of_repeated_draw
import Theorems.hex_ef.hex_1c.Thm_APFPaper5_K1_repeated_draw_bounded

set_option autoImplicit false











namespace APFPaper5.K1
end APFPaper5.K1
open APFPaper5.K1

theorem APFPaper5.K1.Foundation.overlap_billed_once {Rec : Type*} [DecidableEq Rec] (w : Rec → ℝ)
    (hw : ∀ r : Rec, 0 ≤ w r) (K L : Finset Rec) :
    ∑ r ∈ K ∪ L, w r ≤ ∑ r ∈ K, w r + ∑ r ∈ L, w r := by sorry
