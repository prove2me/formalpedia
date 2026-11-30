-- Prove2me | solution 1 for PositivityTheory.RgJS.ElementarySymmetricRelation.coeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:49:15.948669+00:00
-- url     : https://prove2.me/submissions/f9b5160b-c66e-4b8f-b5ca-217ab4cadc0c

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Theorems.hex_10.hex_cf.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_geom_mul
import Theorems.hex_6f.hex_9b.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_key
import Theorems.hex_fd.hex_a7.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_coeff_prod_one_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}
namespace PositivityTheory.RgJS.ElementarySymmetricRelation
theorem _root_.solution (α : Fin m → ℂ) (i : Fin m) (p : ℕ) :
    α i ^ p = ∑ k ∈ range (p + 1), hN k α * ((-1) ^ (p - k) * eEx α i (p - k)) := by
  classical
  have hsplit : (∏ l, (1 - C (α l) * X : PowerSeries ℂ)) =
      (1 - C (α i) * X) * ∏ l ∈ univ.erase i, (1 - C (α l) * X) :=
    (Finset.mul_prod_erase univ _ (mem_univ i)).symm
  have hg : (PowerSeries.mk fun n => α i ^ n : PowerSeries ℂ) =
      (PowerSeries.mk fun p => hN p α) * ∏ l ∈ univ.erase i, (1 - C (α l) * X) := by
    calc (PowerSeries.mk fun n => α i ^ n : PowerSeries ℂ)
        = (PowerSeries.mk fun n => α i ^ n) * ((PowerSeries.mk fun p => hN p α) * ∏ l, (1 - C (α l) * X)) := by rw [key, mul_one]
      _ = ((PowerSeries.mk fun n => α i ^ n) * (1 - C (α i) * X)) *
            ((PowerSeries.mk fun p => hN p α) * ∏ l ∈ univ.erase i, (1 - C (α l) * X)) := by rw [hsplit]; ring
      _ = _ := by rw [geom_mul, one_mul]
  have hc := congrArg (coeff p) hg
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mk, coeff_prod_one_sub]
  rfl
end PositivityTheory.RgJS.ElementarySymmetricRelation
