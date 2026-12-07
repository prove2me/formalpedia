-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.firstChern_compatible_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:58:10.004239+00:00
-- url     : https://prove2.me/submissions/971062a4-dde3-4bfe-b670-78480921419b

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Theorems.hex_7b.hex_28.Thm_CrystallineSemistableComparison_B_dd_red
import Theorems.hex_ad.hex_73.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_exu
import Theorems.hex_5a.hex_89.Thm_CrystallineSemistableComparison_HT_constant_weight_sum_bound_isFirstChernJ_base_change
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_CompanionTheory_FirstChernClassFactorial_factorial_acr
import Theorems.hex_85.hex_c1.Thm_GlobalTheory_CompanionTheory_LogMulPf_factorial_acr
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* OC l)
    (D : E.LineData X) (hD : sSup (Pb.𝒱D D) = ⊤) :
    ∃ x : ∀ n, H (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn 2,
      (∀ n, constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D ((base l).cris n) (l * n) (x n)) ∧
      ∀ n, (pdOm (CrystallineSemistableComparison.SH.redM (B.schFn q) κ false n) (RingHom.id _) (B.red_cris _ n.le_succ) 1).pull 2 (x (n + 1)) = x n := by
  have ex : ∀ n, ∃! x, constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D
      ((base l).cris n) (l * n) x := fun n =>
    constant_weight_sum_bound.exu (B.DD false (base l) n) l (Fact.out : l.Prime).ne_zero q (B.κb κ false n) D hD
      ((base l).cris n) (l * n) (GlobalTheory.CompanionTheory.FirstChernClassFactorial.factorial_acr n _ le_rfl)
  choose x hx hu using ex
  exact ⟨x, hx, fun n => hu n _ (constant_weight_sum_bound.isFirstChernJ_base_change (b := B.bs l false (n + 1)) (b' := B.bs l false n) ((base l).red n.le_succ) rfl
    (B.dd_red false _ n.le_succ) (Ideal.quotientMap _ _ (B.red_le false n.le_succ)) (B.red_κb κ false n.le_succ) (fun _ _ _ => rfl)
    _ _ (B.red_cris _ n.le_succ) D (Nat.mul_le_mul_left l n.le_succ) (fun j hj => GlobalTheory.CompanionTheory.FirstChernClassFactorial.factorial_acr n j hj)
    (x (n + 1)) (hx (n + 1)))⟩
end CrystallineSemistableComparison.HT
