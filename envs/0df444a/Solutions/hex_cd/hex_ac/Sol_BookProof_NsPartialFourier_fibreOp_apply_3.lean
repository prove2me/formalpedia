-- Prove2me | solution 3 for BookProof.NsPartialFourier.fibreOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:28.338483+00:00
-- url     : https://prove2.me/submissions/4e33b74b-249b-4a90-86dd-a39e687eaa75

-- Generated from ChapterNsPartialFourier.lean — theorem BookProof.NsPartialFourier.fibreOp_apply
import Mathlib
import Definitions.hex_85.hex_d2.Def_ChapterNsPartialFourier
open BookProof.NsPartialFourier



open MeasureTheory SchwartzMap FourierTransform LineDeriv

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace F] [CompleteSpace G] in
theorem solution (T : F →L[ℂ] G) (f : Lp F 2 (volume : Measure V)) :
    fibreOp V T f = T.compLp f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fibreOp; try unfold T.compLp; first | rfl | simp_all | ring | omega | grind | aesop)
