-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.prefixLe_teich_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:39.079255+00:00
-- url     : https://prove2.me/submissions/b1ad97b5-9e65-4868-bd55-9924dafc879f

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_96.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_teich
import Theorems.hex_b0.hex_ba.Thm_GroundTheory_PAdicHodge_TeichLift_inv_pow_pos_le_one
import Theorems.hex_da.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_le_rpow_mix
import Theorems.hex_2e.hex_92.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_add
import Theorems.hex_79.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_teich_add_sub_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {a c : L} {B η : ℝ} (ha : ‖a‖ ≤ B) (hc : ‖c‖ ≤ B) (hac : ‖a - c‖ ≤ η)
    (hη : 0 ≤ η) (hηB : η ≤ B) (k : ℕ) :
    T.PrefixLe (T.teich a - T.teich c) k
      (B ^ (1 - ((p ^ k : ℕ) : ℝ)⁻¹) * η ^ ((p ^ k : ℕ) : ℝ)⁻¹) := by
  obtain ⟨ht0, ht1⟩ := inv_pow_pos_le_one (p := p) k
  have hD := T.prefixLe_teich_add_sub_of_le (a := c) (e := a - c) hc hac hη hηB k
  rw [add_sub_cancel] at hD
  have hE : T.PrefixLe (T.teich (a - c)) k
      (B ^ (1 - ((p ^ k : ℕ) : ℝ)⁻¹) * η ^ ((p ^ k : ℕ) : ℝ)⁻¹) := by
    intro m hm
    rw [coeff_teich]
    split_ifs
    · exact hac.trans (le_rpow_mix hη hηB ht1)
    · rw [norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (hη.trans hηB) _) (Real.rpow_nonneg hη _)
  have := T.prefixLe_add hD hE
  rwa [show T.teich a - T.teich c - T.teich (a - c) + T.teich (a - c) = T.teich a - T.teich c by
    ring] at this
end GroundTheory.PAdicHodge.TeichLift
