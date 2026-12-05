-- Prove2me | solution 1 for GlobalTheory.WTop.mulVec_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:51:01.170059+00:00
-- url     : https://prove2.me/submissions/2ebf3af8-79b4-4b3b-b7c1-fcf0f1db1496

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSolutionOfApproxModPhiXiMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WTop
theorem solution {R ι : Type} [CommRing R] [Fintype ι] (N : Matrix ι ι R) (a b : ι → R) (s : R) (i : ι) :
    N.mulVec (fun j => a j + s * b j) i = N.mulVec a i + s * N.mulVec b i := by
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring
