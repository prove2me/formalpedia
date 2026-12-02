-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.frobAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:28.493324+00:00
-- url     : https://prove2.me/submissions/62c5e7ba-6a4b-4309-96ca-22747a740f24

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution {R : Type} [CommRing R] (q n : ℕ) (hq : q = 1 ∨ (q.Prime ∧ (q : R) = 0)) (a b : R) :
    (a + b) ^ (q ^ n) = a ^ (q ^ n) + b ^ (q ^ n) := by
  rcases hq with rfl | ⟨hpr, h0⟩
  · simp
  · rcases subsingleton_or_nontrivial R with hs | hs
    · exact Subsingleton.elim _ _
    · have : Fact q.Prime := ⟨hpr⟩
      have : CharP R q := (CharP.charP_iff_prime_eq_zero hpr).mpr h0
      exact add_pow_char_pow a b q n
end LateralTheory.E.LocTensorPf
