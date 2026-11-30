-- Prove2me | Theorems.hex_37.hex_1c.Thm_SoberonConvexBody_symmDiff_eq_sdiff_of_subset
-- name    : SoberonConvexBody.symmDiff_eq_sdiff_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:10.913106+00:00
-- url     : https://prove2.me/theorems/371cd747-767e-5e71-b9de-ee2464b8f73c
-- title:
--   Soberon Convex Body: symm Diff eq sdiff of subset
-- statement:
--   If `B ⊆ A`, their symmetric difference is simply `A \ B`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L189-L200
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L189-L200

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.symmDiff_eq_sdiff_of_subset {A B : Set E4} (hBA : B ⊆ A) :
    symmDiff A B = A \ B := by sorry
