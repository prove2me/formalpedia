-- Prove2me | solution 2 for GroundTheory.PAdicHodge.DMTeich.isInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:36.945606+00:00
-- url     : https://prove2.me/submissions/363bf9f6-7df9-4e62-a679-799a0ed4797e

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_f8.hex_6c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mono
import Theorems.hex_bd.hex_00.Thm_GroundTheory_PAdicHodge_DMTeich_ord_eq
import Theorems.hex_fc.hex_fe.Thm_GroundTheory_PAdicHodge_DMTeich_isInt_ord
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution {a : T.B} (ha : a ≠ 0) {n : ℤ} : IsInt U n a ↔ n ≤ ord U a := by
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact ha hw
    obtain ⟨t, u, rfl⟩ := exists_eq_pow_mul_unit U hw0
    have : ord U a = n + t := by
      refine ord_eq (u := u) ?_
      rw [hw, map_mul, map_pow, algebraMap_ϖ0, zpow_add₀ U.ϖ_ne_zero, zpow_natCast]
      ring
    omega
  · intro h
    exact (isInt_ord a).mono h
end GroundTheory.PAdicHodge.DMTeich
