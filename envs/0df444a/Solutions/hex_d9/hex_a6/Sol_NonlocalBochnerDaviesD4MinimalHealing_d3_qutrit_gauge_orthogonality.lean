-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.d3_qutrit_gauge_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:06:40.40096+00:00
-- url     : https://prove2.me/submissions/c290f203-e30f-4df0-8445-909e58016af5

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_c7.hex_3d.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_pos_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (eps sg sh : Int) :
    let H2 := qutrit2H eps
    let L1 := qutritL1 eps
    let L2 := qutritL2 sg
    let L3 := qutritL3 sg
    let L4 := qutritL4 sg
    let L5 := qutritL5 sh
    let orthRe (L : Mat3) := Mat3.trace (Mat3.mul H2 (Mat3.add (Mat3.dag L) L)) = ZI.zero
    let orthIm (L : Mat3) := Mat3.trace (Mat3.mul H2 (Mat3.mulI (Mat3.sub (Mat3.dag L) L))) = ZI.zero
    orthRe L1 ∧ orthIm L1 ∧
    orthRe L2 ∧ orthIm L2 ∧
    orthRe L3 ∧ orthIm L3 ∧
    orthRe L4 ∧ orthIm L4 ∧
    orthRe L5 ∧ orthIm L5 ∧
    -- And H2 is strictly nonzero whenever eps != 0 (Tr(H2 * H2) = 2*eps^2 > 0):
    (Mat3.trace (Mat3.mul H2 H2) = ⟨2 * eps * eps, 0⟩) ∧
    (eps ≠ 0 → 2 * eps * eps > 0) := by
  simp only [qutrit2H, qutritL1, qutritL2, qutritL3, qutritL4, qutritL5,
             Mat3.trace, Mat3.mul, Mat3.add, Mat3.sub, Mat3.dag, Mat3.mulI,
             ZI.add, ZI.sub, ZI.mul, ZI.conj, ZI.mulI, ZI.zero]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind,
          by grind, by grind, by grind, by grind, by grind, ?_⟩
  intro hne
  have hsq : eps * eps > 0 := by
    by_cases hpos : eps > 0
    · exact mul_pos_int hpos hpos
    · have hneg : -eps > 0 := by omega
      have heq : eps * eps = (-eps) * (-eps) := by grind
      rw [heq]; exact mul_pos_int hneg hneg
  have heq2 : 2 * eps * eps = 2 * (eps * eps) := by grind
  omega
