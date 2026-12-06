-- Prove2me | solution 1 for UpperTheory.Gal.Seam.Spec.eqv_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:34.684751+00:00
-- url     : https://prove2.me/submissions/c7649458-6e21-41cb-a427-d4c563cc2ee2

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
namespace UpperTheory.Gal.Seam.Spec
theorem _root_.solution (e : IsoFam K) (he : IsoNat e) {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K.1))
    (p : Y ⟶ Spec (CommRingCat.of K.1)) [Smooth q] [IsProper q] [Smooth p] [IsProper p] (u : X ⟶ Y) (hu : u ≫ p = q)
    (a j m : ℕ) (h : a + j = m) (x : CrystallineSemistableComparison.HT.Hdg p a m) :
    eqv e q a j m h (CrystallineSemistableComparison.HT.pullH u hu a m x) = CrystallineSemistableComparison.Om.pullC u hu a j (eqv e p a j m h x) := by
  subst h
  exact he q p u hu a j x
end UpperTheory.Gal.Seam.Spec
