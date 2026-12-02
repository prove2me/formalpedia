-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:57.764782+00:00
-- url     : https://prove2.me/submissions/0dd0ba53-5cc2-4898-82d8-5b9452a2fb98

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Theorems.hex_06.hex_4a.Thm_LateralTheory_E_IdemCoverPf_E_mul_one_sub
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution (r : Ideal (D C)) [r.IsPrime] (s : D C) :
    ∃ ε : D C, ε ∉ r ∧ ∃ c : C, ε * s = ε * algebraMap C (D C) c := by
  obtain ⟨x, hx⟩ := s
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases hc : Ei c ∈ r
    · refine ⟨1 - Ei c, fun h => r.ne_top_iff_one.1 (Ideal.IsPrime.ne_top inferInstance) ?_, 0, ?_⟩
      · have := r.add_mem h hc; simpa using this
      · rw [map_zero, mul_zero, mul_comm]; exact E_mul_one_sub c
    · refine ⟨Ei c, hc, 1, ?_⟩
      rw [map_one, mul_one]
      apply Subtype.ext; funext p
      show e C c p * e C c p = e C c p
      unfold e; split_ifs <;> simp
  | algebraMap c => exact ⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) (r.eq_top_of_isUnit_mem h isUnit_one), c, rfl⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨ε1, h1, c1, e1⟩ := ihx
    obtain ⟨ε2, h2, c2, e2⟩ := ihy
    refine ⟨ε1 * ε2, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim h1 h2, c1 + c2, ?_⟩
    have : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : D C) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add]
    linear_combination ε2 * e1 + ε1 * e2
  | mul x y hx hy ihx ihy =>
    obtain ⟨ε1, h1, c1, e1⟩ := ihx
    obtain ⟨ε2, h2, c2, e2⟩ := ihy
    refine ⟨ε1 * ε2, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim h1 h2, c1 * c2, ?_⟩
    have : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : D C) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul]
    linear_combination (ε2 * ⟨y, hy⟩) * e1 + (ε1 * algebraMap C (D C) c1) * e2
end LateralTheory.E.IdemCoverPf
