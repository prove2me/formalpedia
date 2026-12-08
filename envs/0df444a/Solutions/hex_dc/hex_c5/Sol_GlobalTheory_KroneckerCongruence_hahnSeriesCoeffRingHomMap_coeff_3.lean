-- Prove2me | solution 3 for GlobalTheory.KroneckerCongruence.hahnSeriesCoeffRingHomMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:46.798438+00:00
-- url     : https://prove2.me/submissions/f5a70920-b545-4db9-805c-ba3e7d4fa53d

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
theorem solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : HahnSeries ℚ R) (r : ℚ) :
    (hahnSeriesCoeffRingHomMap f x).coeff r = f (x.coeff r) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold x.coeff; first | rfl | ring | abel | norm_num | simp_all | grind)
