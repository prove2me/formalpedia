-- Prove2me | solution 1 for UpperTheory.P2.mvd_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T03:49:09.214084+00:00
-- url     : https://prove2.me/submissions/3f50b88c-91d7-4f5d-8acb-68e4c67df9b0

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_13.hex_06.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoCore
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_fa.hex_8a.Thm_UpperTheory_mayerVietorisConnecting_exists_unique_additive_exact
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory UpperTheory.P2
variable {q : ℕ} [NeZero q]
namespace UpperTheory.P2
theorem _root_.solution {R : Type} [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E) (hc : Cover2 R f g) (F : Shv R) (n : ℤ)
    {c : H R (pullback f g) F n} {x : H R E F (n + 1)} (h : IsMVd f g F n c x) : IsMVd f g F n (-c) (-x) := by
  have M := ((UpperTheory.mayerVietorisConnecting_exists_unique_additive_exact R F n).1 f g hc)
  obtain ⟨y, hy⟩ := M.1 (-c)
  have h0 := M.2.2.1 _ _ _ _ h hy
  rw [add_neg_cancel] at h0
  have h1 : x + y = 0 := (M.2.2.2.1 _ _ h0).2 ⟨0, 0, by simp⟩
  rwa [eq_neg_of_add_eq_zero_right h1] at hy
end UpperTheory.P2
