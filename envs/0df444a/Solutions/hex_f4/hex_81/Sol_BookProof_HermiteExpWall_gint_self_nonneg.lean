-- Prove2me | solution 1 for BookProof.HermiteExpWall.gint_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-10T20:56:35.2925+00:00
-- url     : https://prove2.me/submissions/7887a4a5-f111-4152-b626-12a18ffd9f9f

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.gint_self_nonneg
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.HermiteCore
open BookProof.QgHermiteCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section
open BookProof.HermiteExpWall

theorem solution(q : Polynomial ℝ) : 0 ≤ gint (q * q) := by
  unfold gint
  apply MeasureTheory.integral_nonneg
  intro x
  simp only [Polynomial.eval_mul]
  exact mul_nonneg (mul_self_nonneg _) (by unfold gaussW; positivity)
