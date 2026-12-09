-- Prove2me | Theorems.hex_0a.hex_73.Thm_ManyPts_smooth_p3_g1
-- name    : ManyPts.smooth_p3_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:44:40.44999+00:00
-- url     : https://prove2.me/theorems/0a739e13-4b4f-5c8a-84e0-dd7cc898681f
-- title:
--   Bezout smoothness identity for the genus-1 curve over F_3
-- statement:
--   For the same polynomial f over F_3, explicit polynomials u, v satisfy u*f + v*f' = 1 in F_3[x], as checked by `bezoutOK`. This polynomial identity is equivalent to f being squarefree, which (by the Jacobian criterion, argued conventionally) is the smoothness of the affine model y^2 = f(x). The identity is verified by the Lean kernel.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.smooth_p3_g1 : bezoutOK [1,2,0,1] [0] [2] 3 = true := by sorry
