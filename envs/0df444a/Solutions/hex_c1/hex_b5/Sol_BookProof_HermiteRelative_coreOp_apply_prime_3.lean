-- Prove2me | solution 3 for BookProof.HermiteRelative.coreOp_apply_prime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:49.290198+00:00
-- url     : https://prove2.me/submissions/78da7d0a-814a-4d0c-b9c3-ad759927db45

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coreOp; try unfold coreEquiv; try unfold coreEquiv.symm; first | rfl | omega | ring | norm_num | simp_all | grind)
