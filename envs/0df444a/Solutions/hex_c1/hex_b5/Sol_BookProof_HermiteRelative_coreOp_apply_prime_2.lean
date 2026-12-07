-- Prove2me | solution 2 for BookProof.HermiteRelative.coreOp_apply_prime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:24:43.441102+00:00
-- url     : https://prove2.me/submissions/eb955518-a547-4e44-bf40-24b293648f84

-- Generated from ChapterHermiteRelativeBound.lean — theorem BookProof.HermiteRelative.coreOp_apply'
import Mathlib
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
open BookProof.HermiteRelative









open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}





variable {d : ℕ}
theorem solution (T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ)
    (x : polyGaussCore (d := d)) : coreOp T x = coreEquiv (T (coreEquiv.symm x)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
