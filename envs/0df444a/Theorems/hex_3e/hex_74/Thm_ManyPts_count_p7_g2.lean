-- Prove2me | Theorems.hex_3e.hex_74.Thm_ManyPts_count_p7_g2
-- name    : ManyPts.count_p7_g2
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:05.513176+00:00
-- url     : https://prove2.me/theorems/3e74ccd5-f0a3-54e8-959d-f331589f7119
-- title:
--   Point enumeration of a genus-2 hyperelliptic curve over F_7 has cardinality 16
-- statement:
--   For an explicit squarefree polynomial f over the prime field F_7, the finite enumeration `npoints f 7` -- the affine solutions of y^2 = f(x) together with the points at infinity -- has cardinality 16. This is the point count of the smooth projective model, which realises the lower endpoint N_7(2) = 16 of the corresponding cell in the tables of curves with many points. The equality is evaluated by the Lean kernel; it is a statement about the finite enumeration, and the identification with the rational points of the smooth projective curve is argued conventionally in the accompanying paper.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.count_p7_g2 : npoints [1,0,0,0,0,0,1] 7 = 16 := by sorry
