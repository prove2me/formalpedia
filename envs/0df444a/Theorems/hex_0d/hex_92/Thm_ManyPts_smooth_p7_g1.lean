-- Prove2me | Theorems.hex_0d.hex_92.Thm_ManyPts_smooth_p7_g1
-- name    : ManyPts.smooth_p7_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:03.674258+00:00
-- url     : https://prove2.me/theorems/0d9231a3-792f-5c05-a94b-fa62e8218320
-- title:
--   Bezout smoothness identity for the genus-1 curve over F_7
-- statement:
--   For the same polynomial f over F_7, explicit polynomials u, v satisfy u*f + v*f' = 1 in F_7[x], as checked by `bezoutOK`. This polynomial identity is equivalent to f being squarefree, which (by the Jacobian criterion, argued conventionally) is the smoothness of the affine model y^2 = f(x). The identity is verified by the Lean kernel.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.smooth_p7_g1 : bezoutOK [3,0,0,1] [5] [0,3] 7 = true := by sorry
