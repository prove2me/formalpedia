-- Prove2me | solution 1 for SquareMaximality.Boundary.window_injection_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:58.115294+00:00
-- url     : https://prove2.me/submissions/53f6b059-edb9-4e1e-a23c-1a6feb8a0187

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_00.hex_ee.Thm_SquareMaximality_Boundary_card_unmarkedVerticalRuns

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S p : ℕ) (V : Finset LatticePoint)
    (hinj : SlidingWindowInjection R S p V) :
    (∑ x ∈ validWindowStarts R p,
        (internalRunStarts S (horizontalSection R S p V x)).card) ≤
      verticalInternalRunCount R S V := by
  rcases hinj with ⟨f⟩
  have hcard : Fintype.card (↑(windowInternalComponents R S p V)) ≤
      Fintype.card (↑(unmarkedVerticalRuns R S V)) :=
    Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_coe, Fintype.card_coe, windowInternalComponents, Finset.card_sigma, card_unmarkedVerticalRuns] at hcard
  exact hcard
end SquareMaximality.Boundary
