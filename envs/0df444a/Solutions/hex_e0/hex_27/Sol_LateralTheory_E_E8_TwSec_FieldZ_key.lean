-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.FieldZ.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:16:21.253795+00:00
-- url     : https://prove2.me/submissions/1a18ff16-ea25-436f-921f-abfc5ab2d241

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Theorems.hex_1a.hex_0b.Thm_LateralTheory_E_E8_TwSec_FieldZ_pow_val
import Theorems.hex_1d.hex_63.Thm_LateralTheory_E_E8_TwSec_FieldZ_ex_spec
import Theorems.hex_1a.hex_d6.Thm_LateralTheory_E_E8_TwSec_FieldZ_rel_le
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]
namespace LateralTheory.E.E8.TwSec.FieldZ
theorem _root_.solution (j : ℤ) (ζ : Prim q K) (c : ZMod q)
    (h : (ULift.up.{1} c • Submodule.Quotient.mk (Finsupp.single ζ (1 : ULift.{1} (ZMod q))) :
      (Prim q K →₀ ULift.{1} (ZMod q)) ⧸ twRel q j K) = 0) : c = 0 := by
  have h2 := congrArg ((twRel q j K).liftQ (Φ j ζ) (rel_le j ζ)) h
  rw [LinearMap.map_smul, Submodule.liftQ_apply, map_zero, Φ, Finsupp.linearCombination_single,
    ex_spec j ζ ζ 1 ((pow_one ζ.1).symm.trans (by rw [pow_val ζ 1, Nat.cast_one, Units.val_one]))] at h2
  have h3 := congrArg ULift.down h2
  simpa using h3
end LateralTheory.E.E8.TwSec.FieldZ
