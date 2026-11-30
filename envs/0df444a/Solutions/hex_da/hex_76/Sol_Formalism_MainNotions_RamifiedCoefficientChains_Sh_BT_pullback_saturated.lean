-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT.pullback_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:43.056245+00:00
-- url     : https://prove2.me/submissions/eafc2c73-1856-41c5-9bf2-6a4d95275c8a

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_f2.hex_11.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_letE_mul_self__7565c717e118
import Theorems.hex_b2.hex_8c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_EE_p_pow_nzd
import Theorems.hex_f4.hex_3f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_q_unit
import Theorems.hex_2e.hex_5f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_span_phi_top
import Theorems.hex_17.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_isBas_letter
import Theorems.hex_17.hex_c5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_pullJ_repr
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_fa.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_pow_cancel
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_42.hex_d0.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16
import Theorems.hex_66.hex_ea.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__A_pow_letE_6113d445d68d
import Theorems.hex_2c.hex_b1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__D_pow_smulA_9f0a2c21df9e
import Theorems.hex_6a.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
theorem _root_.solution (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0) (hR : Ring9 W)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hs : W.s = 1) {R : ℕ}
    (b : Fin R → W.DD T) (hb : ∀ m, b m ∈ W.NΔ T)
    (huniq : ∀ x ∈ W.N T, ∃! a : Fin R → LetA O n, x = ∑ j, a j • b j)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin R → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j) (i : ZMod n)
    (j : ℕ) (x : W.DD T) (s : ℕ) (hx : ((PD.p : ℕ) : O) ^ s • x ∈ pullJ W T i j) :
    x ∈ pullJ W T i j := by
  have hb' := isBas_letter W hR T b hb huniq hΔ i
  have hli := Formalism.MainNotions.UnusedSlot80.SatPW.linInd_φ_pow W T hT hs b hb huniq (q_unit W hR) j
  have hsp := span_phi_top W T hT hs b hb huniq (q_unit W hR) j
  have hx' : ((PD.p : ℕ) : LetA O n) ^ s • x ∈ pullJ W T i j := by
    rwa [← map_natCast (algebraMap O (LetA O n)), ← map_pow, algebraMap_smul]
  obtain ⟨α, hα⟩ := pullJ_repr W T b i hb' j hx'
  have hxm : x ∈ Submodule.span W.EE (Set.range fun m => ((W.φD T) ^ j) (b m)) := by
    rw [hsp]; trivial
  obtain ⟨ε, hε⟩ := (Submodule.mem_span_range_iff_exists_fun W.EE).1 hxm
  have hφb' : ∀ m, ((W.φD T) ^ j) ((letE i : LetA O n) • b m) =
      (letE (i + (j : ZMod n)) : LetA O n) • ((W.φD T) ^ j) (b m) := fun m => by
    rw [Formalism.MainNotions.UnusedSlot80.SatPW.φD_pow_smulA, Formalism.MainNotions.UnusedSlot80.SatPW.φA_pow_letE]
  have hcoef : ∀ m, ((PD.p : ℕ) : W.EE) ^ s * ε m =
      algebraMap (LetA O n) W.EE (α m * letE (i + (j : ZMod n))) := by
    have e1 : ∑ m, (((PD.p : ℕ) : W.EE) ^ s * ε m) • ((W.φD T) ^ j) (b m) =
        ((PD.p : ℕ) : LetA O n) ^ s • x := by
      rw [← hε, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_smul, ← algebraMap_smul W.EE (((PD.p : ℕ) : LetA O n) ^ s), map_pow, map_natCast]
    have e2 : ∑ m, algebraMap (LetA O n) W.EE (α m * letE (i + (j : ZMod n))) • ((W.φD T) ^ j) (b m) =
        ((PD.p : ℕ) : LetA O n) ^ s • x := by
      rw [hα]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [algebraMap_smul, hφb', smul_smul]
    have h0 : ∑ m, (((PD.p : ℕ) : W.EE) ^ s * ε m -
        algebraMap (LetA O n) W.EE (α m * letE (i + (j : ZMod n)))) • ((W.φD T) ^ j) (b m) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e1, e2, sub_self]
    intro m
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 m)
  have hβ : ∀ m, ∃ β : LetA O n, α m * letE (i + (j : ZMod n)) = ((PD.p : ℕ) : LetA O n) ^ s * β := by
    intro m
    apply W.EE_sat
    rw [← hcoef m, Ideal.mem_span_singleton']
    exact ⟨ε m, mul_comm _ _⟩
  choose β hβ using hβ
  have hεβ : ∀ m, ε m = algebraMap (LetA O n) W.EE (β m) := by
    intro m
    apply sub_eq_zero.1
    apply EE_p_pow_nzd W hO s
    rw [mul_sub, hcoef m, hβ m, map_mul, map_pow, map_natCast, sub_self]
  have hβE : ∀ m, β m * letE (i + (j : ZMod n)) = β m := by
    intro m
    apply Formalism.MainNotions.UnusedSlot80.SatW.p_pow_cancel hO s
    rw [← mul_assoc, ← hβ m, mul_assoc, letE_mul_self', hβ m]
  rw [← hε]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [hεβ m, algebraMap_smul, ← hβE m, mul_smul, ← hφb' m]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hb'.1 m, rfl⟩)
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
