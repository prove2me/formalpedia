-- Prove2me | solution 3 for BookProof.NsScalarFourier.nsScalarFourier_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:32.7474+00:00
-- url     : https://prove2.me/submissions/fa5485ed-d606-407e-b432-3c5b839b1df6

-- Generated from ChapterNsScalarFourier.lean — theorem BookProof.NsScalarFourier.nsScalarFourier_apply
import Definitions.hex_97.hex_c0.Def_ChapterNsScalarVectorCurry
import Mathlib
import Definitions.hex_ee.hex_ae.Def_ChapterNsScalarFourier
import Definitions.hex_85.hex_d2.Def_ChapterNsPartialFourier
open BookProof.NsPartialFourier
open BookProof.NsScalarFourier


open MeasureTheory


open BookProof.NsPartialFourier BookProof.NsScalarVectorCurry

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

variable (V W) in
theorem solution (g : Lp ℂ 2 ((volume : Measure V).prod (volume : Measure W))) :
    nsScalarFourier V W g = curryLI (nsPartialFourier V W (curryLI.symm g)) := by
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
  | (try unfold nsScalarFourier; try unfold curryLI; try unfold nsPartialFourier; first | rfl | simp_all | ring | omega | grind | aesop)
