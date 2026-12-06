-- Prove2me | solution 2 for UpperTheory.Gal.KunnethLefschetz.Di.pull_untw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T17:47:41.920002+00:00
-- url     : https://prove2.me/submissions/0565b214-388c-4f6b-b54e-426798a25aa1

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
namespace UpperTheory.Gal.KunnethLefschetz.Di
theorem _root_.solution (hI : In) (q : ℕ) [NeZero q] {E X : Scheme.{0}} (j : E ⟶ X) (x : Ht q (sch.obj X) 2 1)
    (ρ : Ht q (sch.obj X) 0 (-1)) :
    pull _ (sch.map j) _ 2 (untw q x ρ) = untw q (pull _ (sch.map j) _ 2 x) (pull _ (sch.map j) _ 0 ρ) := by
  have key : ∀ (n i : ℤ) (hn : 2 + 0 = n) (hi : 1 + -1 = i), pull _ (sch.map j) (tw q i) n ((cup q x ρ).cast hn hi) =
      (cup q (pull _ (sch.map j) _ 2 x) (pull _ (sch.map j) _ 0 ρ)).cast hn hi := by
    rintro _ _ rfl rfl
    exact (hI.a6nat q).1 (sch.map j) x ρ
  exact key _ _ _ _
end UpperTheory.Gal.KunnethLefschetz.Di
