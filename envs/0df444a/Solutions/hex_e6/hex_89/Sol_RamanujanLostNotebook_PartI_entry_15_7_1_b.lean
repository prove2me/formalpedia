-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_7_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:41:45.558236+00:00
-- url     : https://prove2.me/submissions/4b945c76-e679-4c01-9fd0-5708f5704204

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_87.hex_ef.Def_RamanujanLostNotebook_PartI_ch15_ch15V15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_0d.hex_6f.Def_RNotes_PartI_Chapter15_Entry_15_7_1_Real

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_7_1_b`

Title: Order-fifteen incomplete elliptic integral b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.7.1, p. 352, eq. (15.7.12).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 15)) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) = (1 / 9 : ℝ) * ch15Elliptic (1 / 81 : ℝ)
      (2 * Real.arctan ((1 - ch15V15 q / ch15Epsilon ^ 3) / (1 + ch15V15 q * ch15Epsilon ^ 3) *
        Real.sqrt ((1 + ch15V15 q * ch15Epsilon) * (1 - ch15V15 q * ch15Epsilon ^ 5) /
          ((1 - ch15V15 q / ch15Epsilon) * (1 + ch15V15 q / ch15Epsilon ^ 5))))) (Real.pi / 2) := by
  have hF : ch15F = RNotes.PartI.Chapter15.f := rfl
  have hV : ch15V15 = RNotes.PartI.Chapter15.Entry1571Real.vNat := rfl
  have hE : ch15Elliptic = RNotes.PartI.Chapter15.E := rfl
  have he : ch15Epsilon = RNotes.PartI.Chapter15.eps := rfl
  rw [hF,hV,hE,he,one_mul]
  exact RNotes.PartI.Chapter15.Entry1571Real.entry_integral q hq0 hq1
