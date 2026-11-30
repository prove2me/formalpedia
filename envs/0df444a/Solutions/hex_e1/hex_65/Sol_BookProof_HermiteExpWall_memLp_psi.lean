-- Prove2me | solution 1 for BookProof.HermiteExpWall.memLp_psi
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:04:43.268105+00:00
-- url     : https://prove2.me/submissions/89e2eedc-bb01-4b33-b789-3f7a1aab0aac

-- Generated from ChapterHermiteExpWall.lean — solution of BookProof.HermiteExpWall.memLp_psi
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Theorems.hex_6f.hex_bf.Thm_BookProof_HermiteExpWall_psi_sq
import Theorems.hex_5b.hex_fa.Thm_BookProof_QgHermiteCore_continuous_gaussPoly
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.HermiteExpWall




open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore
open BookProof.GhostField
open BookProof.HermiteCore
open BookProof.QgHermiteCore

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (N : ℕ) : MemLp (psi N) 2 volume := by

  refine (memLp_two_iff_integrable_sq_norm
    ((continuous_gaussPoly _).aestronglyMeasurable)).mpr ?_
  have h := integrable_poly_mul_gaussW ((Polynomial.X : Polynomial ℝ) ^ (2 * N))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show gaussPoly ((Polynomial.X : Polynomial ℝ) ^ N) x = psi N x from rfl, psi_sq]
  simp
