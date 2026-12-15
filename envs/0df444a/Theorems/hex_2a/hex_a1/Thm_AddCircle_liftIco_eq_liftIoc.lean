-- Prove2me | Theorems.hex_2a.hex_a1.Thm_AddCircle_liftIco_eq_liftIoc
-- name    : AddCircle.liftIco_eq_liftIoc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:52.430609+00:00
-- url     : https://prove2.me/theorems/2aa16372-ee86-5e44-a79f-bbb65f7e427c
-- title:
--   Lifts of a periodic function to the circle agree
-- statement:
--   If $f$ has period $p$, then every lift of $f$ to $AddCircle p$ is the same.
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/Topology/Instances/AddCircle/Defs.lean#L54-L57

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

open AddCommGroup Set Function AddSubgroup TopologicalSpace
open Topology
variable {𝕜 B : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜]
open AddCircle
variable [Archimedean 𝕜] {p : 𝕜} [hp : Fact (0 < p)] (a a' : 𝕜) {f : 𝕜 → B} (hf : f.Periodic p)
include hf

theorem AddCircle.liftIco_eq_liftIoc : liftIco p a f = liftIoc p a' f := by sorry
