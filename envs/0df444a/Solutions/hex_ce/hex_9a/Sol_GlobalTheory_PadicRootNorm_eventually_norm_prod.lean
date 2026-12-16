-- Prove2me | solution 1 for GlobalTheory.PadicRootNorm.eventually_norm_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:11:12.901273+00:00
-- url     : https://prove2.me/submissions/b688ca1b-7e3f-4d1f-9dab-76ade7923c5b

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
import Theorems.hex_b8.hex_f6.Thm_GlobalTheory_PadicRootNorm_norm_prod_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d0.hex_ed.Thm_GlobalTheory_Inertia_map_congr
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PadicRootNorm
open Polynomial Filter Topology
variable {l : ℕ} [Fact l.Prime]
open Classical
namespace GlobalTheory.PadicRootNorm
theorem _root_.solution (s : Multiset (PadicAlgCl l)) (M : ℚ_[l][X]) :
    ∀ᶠ n : ℕ in atTop, ‖(s.map fun a => aeval a (M + C ((l : ℚ_[l]) ^ n))).prod‖ =
      ‖(l : ℚ_[l])‖ ^ (n * (s.filter fun a => aeval a M = 0).card) *
        ((s.filter fun a => ¬ aeval a M = 0).map fun a => ‖aeval a M‖).prod := by
  have hl : Tendsto (fun n : ℕ => ‖(l : ℚ_[l])‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one
  have hev : ∀ᶠ n : ℕ in atTop, ∀ a ∈ (s.filter fun a => ¬ aeval a M = 0).toFinset,
      ‖(l : ℚ_[l])‖ ^ n < ‖aeval a M‖ := by
    rw [Filter.eventually_all_finset]
    intro a ha
    have : aeval a M ≠ 0 := (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 ha)).2
    exact (tendsto_order.1 hl).2 _ (norm_pos_iff.2 this)
  filter_upwards [hev] with n hn
  conv_lhs => rw [← Multiset.filter_add_not (fun a => aeval a M = 0) s]
  rw [Multiset.map_add, Multiset.prod_add, norm_mul, norm_prod_map, norm_prod_map]
  congr 1
  · rw [Multiset.map_congr rfl (g := fun _ => ‖(l : ℚ_[l])‖ ^ n), Multiset.map_const',
      Multiset.prod_replicate, ← pow_mul]
    intro a ha
    have h0 : aeval a M = 0 := (Multiset.mem_filter.1 ha).2
    rw [map_add, aeval_C, h0, zero_add, norm_algebraMap', norm_pow]
  · apply congrArg
    apply Multiset.map_congr rfl
    intro a ha
    have hlt := hn a (Multiset.mem_toFinset.2 ha)
    have hc : ‖algebraMap ℚ_[l] (PadicAlgCl l) ((l : ℚ_[l]) ^ n)‖ = ‖(l : ℚ_[l])‖ ^ n := by
      rw [norm_algebraMap', norm_pow]
    rw [map_add, aeval_C, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hc]; exact hlt.ne'),
      hc, max_eq_left hlt.le]
end GlobalTheory.PadicRootNorm
