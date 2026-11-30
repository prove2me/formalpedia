-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCF.bcAt_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:29:45.465093+00:00
-- url     : https://prove2.me/submissions/5a042eaa-da55-4158-bf22-42d1300374d3

import Definitions.hex_7f.hex_2e.Def_Formalism_SharpRestriction_LevelLetterCocycles_BcAtDesc
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_43.hex_c1.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeOfCoefficientJump
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_c7.hex_33.Thm_Formalism_MainNotions_RamifiedCoefficientChains_len_quot_nat
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4b.hex_d4.Thm_Formalism_MainNotions_UnusedSlot80_BCF_isFrac_OL
import Theorems.hex_9c.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_BCW_bcAt_desc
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
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.UnusedSlot80.BCW
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.UnusedSlot80.BCF
theorem _root_.solution (hJ : Formalism.MainNotions.N.GlobalTheory.CoefJumpGen) (Th : LocTheory) (K LL LL' : FinExt l)
    (hLL : LL.1 ≤ LL'.1) :
    Formalism.MainNotions.WachCoordinates.BCAt ((Th l).PD K) (LL := ↥LL.1) (O := ↥(OL LL)) (O' := ↥(OL LL'))
      (IntermediateField.inclusion hLL) := by
  letI iA : Algebra ↥LL.1 ↥LL'.1 := (IntermediateField.inclusion hLL).toRingHom.toAlgebra
  haveI tA : IsScalarTower ℚ_[l] ↥LL.1 ↥LL'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hLL).commutes x).symm
  letI iO : Algebra ↥(OL LL) ↥(OL LL') := (jO hLL).toAlgebra
  letI sO : SMul ↥(OL LL) ↥(OL LL') := iO.toSMul
  haveI t1 : IsScalarTower ↥(OL LL) ↥(OL LL') ↥LL'.1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := isFrac_OL LL
  have hc : Continuous (algebraMap ↥LL.1 ↥LL'.1) := by
    refine continuous_induced_rng.2 ?_
    exact continuous_subtype_val
  have hO' : Function.Injective (algebraMap ↥(OL LL') ↥LL'.1) := Subtype.val_injective
  have hjO : Function.Injective (algebraMap ↥(OL LL) ↥(OL LL')) := by
    intro a b h
    have h1 := congrArg (fun x : ↥(OL LL') => ((x : ↥LL'.1) : Om l)) h
    exact Subtype.ext (Subtype.ext h1)

  haveI tZ : IsScalarTower ℤ_[l] ↥(OL LL) ↥(OL LL') := IsScalarTower.of_algebraMap_eq fun z => by
    apply Subtype.ext; apply Subtype.ext
    show ((algebraMap ℤ_[l] ↥(OL LL') z : ↥LL'.1) : Om l) = ((algebraMap ℤ_[l] ↥(OL LL) z : ↥LL.1) : Om l)
    simp only [SubalgebraClass.coe_algebraMap]
    rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL'.1, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL.1]
    rfl
  haveI : Module.Finite ↥(OL LL) ↥(OL LL') := Module.Finite.of_restrictScalars_finite ℤ_[l] _ _
  haveI : FaithfulSMul ↥(OL LL) ↥(OL LL') := (faithfulSMul_iff_algebraMap_injective _ _).2 hjO
  haveI : Module.IsTorsionFree ↥(OL LL) ↥(OL LL') := ⟨fun r hr a b hab => by
    have hr0 : algebraMap ↥(OL LL) ↥(OL LL') r ≠ 0 := fun h => hr.ne_zero (hjO (h.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hab
    exact mul_left_cancel₀ hr0 hab⟩
  haveI : Module.Free ↥(OL LL) ↥(OL LL') := Module.free_of_finite_type_torsion_free'
  let bO := Module.Free.chooseBasis ↥(OL LL) ↥(OL LL')

  haveI : FiniteDimensional ℚ_[l] ↥LL'.1 := LL'.2
  haveI : IsIntegralClosure ↥(OL LL') ℤ_[l] ↥LL'.1 := integralClosure.isIntegralClosure ℤ_[l] ↥LL'.1
  haveI : IsLocalization (Algebra.algebraMapSubmonoid ↥(OL LL') (nonZeroDivisors ℤ_[l])) ↥LL'.1 :=
    IsIntegralClosure.isLocalization ℤ_[l] ℚ_[l] ↥LL'.1 ↥(OL LL')
  let b : Module.Free.ChooseBasisIndex ↥(OL LL) ↥(OL LL') → ↥LL'.1 :=
    fun i => algebraMap ↥(OL LL') ↥LL'.1 (bO i)
  have hliO : LinearIndependent ↥(OL LL) b :=
    bO.linearIndependent.map' (IsScalarTower.toAlgHom ↥(OL LL) ↥(OL LL') ↥LL'.1).toLinearMap
      (LinearMap.ker_eq_bot.2 hO')
  have hli : LinearIndependent ↥LL.1 b := linInd_frac (O := ↥(OL LL)) b hliO
  have hy : ∀ a : ↥(OL LL'), algebraMap ↥(OL LL') ↥LL'.1 a ∈ Submodule.span ↥LL.1 (Set.range b) := by
    intro a
    rw [← bO.sum_repr a, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : algebraMap ↥(OL LL') ↥LL'.1 (bO.repr a i • bO i) =
        (algebraMap ↥(OL LL) ↥LL.1 (bO.repr a i)) • b i := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsp : ⊤ ≤ Submodule.span ↥LL.1 (Set.range b) := by
    intro x _
    obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid ↥(OL LL') (nonZeroDivisors ℤ_[l])) x
    obtain ⟨z, hz, hzs⟩ := s.2
    have e1 : algebraMap ↥(OL LL') ↥LL'.1 (s : ↥(OL LL')) = algebraMap ℚ_[l] ↥LL'.1 (z : ℚ_[l]) := by
      rw [← hzs, ← IsScalarTower.algebraMap_apply ℤ_[l] ↥(OL LL') ↥LL'.1,
        IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL'.1]
      rfl
    have hz0 : (z : ℚ_[l]) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.coe_ne_zero ⟨z, hz⟩ (PadicInt.coe_eq_zero.1 h0)
    have hq : algebraMap ℚ_[l] ↥LL'.1 (z : ℚ_[l]) ≠ 0 := (map_ne_zero _).2 hz0
    have hxe : x = algebraMap ↥LL.1 ↥LL'.1 (algebraMap ℚ_[l] ↥LL.1 (z : ℚ_[l])⁻¹) *
        algebraMap ↥(OL LL') ↥LL'.1 a := by
      rw [← IsScalarTower.algebraMap_apply, map_inv₀, ← hx, e1]
      field_simp
    rw [hxe, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hy a)
  let bL := Module.Basis.mk hli hsp
  have hb : ∀ i, bL i = algebraMap ↥(OL LL') ↥LL'.1 (bO i) := fun i => Module.Basis.mk_apply hli hsp i
  have hlin : ∀ φ : ↥LL'.1 →ₗ[↥LL.1] ↥LL.1, Continuous φ := fun φ =>
    LinearMap.continuous_of_finiteDimensional (φ.restrictScalars ℚ_[l])
  have hk : lenOl ((Th l).PD K) (O := ↥(OL LL)) ≠ ⊤ := by
    have hp : (((((Th l).PD K).p : ℕ)) : ↥(OL LL)) ≠ 0 := by
      rw [(Th l).PD_p K]
      intro h0
      have h1 := congrArg (algebraMap ↥(OL LL) ↥LL.1) h0
      rw [map_natCast, map_zero] at h1
      exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h1
    obtain ⟨k, hk⟩ := Formalism.MainNotions.RamifiedCoefficientChains.len_quot_nat _ hp
    unfold lenOl
    rw [hk]
    exact ENat.natCast_ne_top k
  have e : IsScalarTower.toAlgHom ℚ_[l] ↥LL.1 ↥LL'.1 = IntermediateField.inclusion hLL :=
    AlgHom.ext fun _ => rfl
  rw [← e]
  exact bcAt_desc ((Th l).PD K) hc hO' hJ bO bL hb hlin hk
end Formalism.MainNotions.UnusedSlot80.BCF
