-- Prove2me | solution 1 for GlobalTheory.CEval.isHausdorff_of_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:11:08.294501+00:00
-- url     : https://prove2.me/submissions/4c45ab02-de1b-44b3-b5cb-454d3e98a639

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
import Theorems.hex_ef.hex_bf.Thm_GlobalTheory_CEval_eq_zero_of_projective
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_CEval_dvd_of_smodEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.CEval
namespace GlobalTheory.CEval
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    [Module.Projective O A] (p : ℕ) [IsHausdorff (Ideal.span {(p : O)}) O] :
    IsHausdorff (Ideal.span {(p : A)}) A := by
  refine ⟨fun y hy => eq_zero_of_projective (O := O) p y fun m => ?_⟩
  have := dvd_of_smodEq p m (hy m)
  rw [sub_zero] at this
  obtain ⟨z, hz⟩ := this
  refine ⟨z, ?_⟩
  rw [hz, Algebra.smul_def, map_pow, map_natCast]
end GlobalTheory.CEval
