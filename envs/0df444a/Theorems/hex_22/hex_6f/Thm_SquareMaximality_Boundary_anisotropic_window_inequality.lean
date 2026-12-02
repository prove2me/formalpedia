-- Prove2me | Theorems.hex_22.hex_6f.Thm_SquareMaximality_Boundary_anisotropic_window_inequality
-- name    : SquareMaximality.Boundary.anisotropic_window_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:03.916095+00:00
-- url     : https://prove2.me/theorems/226f4521-8577-5513-b0ed-4712539498eb
-- title:
--   Boundary: anisotropic window inequality
-- statement:
--   Equation `anisotropic-window`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L347-L384
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L347-L384

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.anisotropic_window_inequality (R S p q : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) (hp : p ≤ R) (hq : q ≤ S)
    (hinj : SlidingWindowInjection R S p V) :
    (meetingRectangleWindowStarts R S p q V).card ≤
      V.card + p * horizontalInternalRunCount R S V +
        q * verticalInternalRunCount R S V := by sorry
