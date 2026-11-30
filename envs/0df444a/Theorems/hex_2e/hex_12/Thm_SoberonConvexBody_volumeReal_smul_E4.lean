-- Prove2me | Theorems.hex_2e.hex_12.Thm_SoberonConvexBody_volumeReal_smul_E4
-- name    : SoberonConvexBody.volumeReal_smul_E4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:33.202526+00:00
-- url     : https://prove2.me/theorems/2e12fe5d-9611-5e38-91ce-e6ec95793d72
-- title:
--   Soberon Convex Body: volume Real smul E4
-- statement:
--   Real-valued form of Haar scaling in dimension four.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L168-L175
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L168-L175

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.volumeReal_smul_E4
    {r : ℝ} (hr : 0 ≤ r) (A : Set E4) (_hA : volume A ≠ ⊤) :
    volume.real (r • A) = r^4 * volume.real A := by sorry
