-- Prove2me | solution 2 for QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:21.087303+00:00
-- url     : https://prove2.me/submissions/b2ae0253-f733-4183-b3e3-a2327c74b3ff

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic
import Definitions.hex_d7.hex_69.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_AxialCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory
theorem solution (x : Ambient) : (axialEquiv x).1 = x 0 := by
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
  | (try unfold axialEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
