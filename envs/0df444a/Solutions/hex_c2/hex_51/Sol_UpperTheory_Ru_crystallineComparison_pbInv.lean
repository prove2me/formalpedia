-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.pbInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:14:17.671772+00:00
-- url     : https://prove2.me/submissions/4cf2029b-ac8c-4689-90eb-3591fb1d046d

import Definitions.hex_54.hex_42.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GalAwayCongr
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_e9.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackFinRelation
import Theorems.hex_7d.hex_24.Thm_GlobalTheory_CompanionTheory_TensOne_hK
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_bd.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_bCris_fixed_mem_maxUnramified
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller
import Theorems.hex_b3.hex_2f.Thm_GroundTheory_PAdicHodge_EigenWitt_norm_natCast_p_lt_one
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_39.hex_5b.Thm_GroundTheory_PAdicHodge_Moves_pow
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_91.hex_47.Thm_GroundTheory_PAdicHodge_mem_maxUnramified
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_b3.hex_97.Thm_GroundTheory_PAdicHodge_norm_natCast_p_algCl_lt_one
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison GroundTheory.PAdicHodge
namespace UpperTheory.Ru.crystallineComparison.PBI
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
section
set_option backward.isDefEq.respectTransparency false
private theorem wexp {k : Type} [Field k] [CharP k l] [PerfectRing k l] (τ : WittVector l k →+* OC l) (Z : Set (OC l))
    (hstep : ∀ x ∈ Z, ∃ (a : k) (x' : OC l), x' ∈ Z ∧ x = τ (WittVector.teichmuller l a) + (l : OC l) * x') :
    ∀ x ∈ Z, ∃ w, τ w = x := by
  have hs : ∀ x : Z, ∃ (a : k) (x' : Z), (x : OC l) = τ (WittVector.teichmuller l a) + (l : OC l) * x' := fun x => by
    obtain ⟨a, x', h, e⟩ := hstep x x.2
    exact ⟨a, ⟨x', h⟩, e⟩
  choose A N hAN using hs
  let E : Z → WittVector l k := fun x => WittVector.mk l (fun i => A (N^[i] x) ^ l ^ i)
  have hcoeff : ∀ x i, (E x).coeff i = A (N^[i] x) ^ l ^ i := fun x i => rfl
  have hE : ∀ x, E x = WittVector.teichmuller l (A x) + (l : WittVector l k) * E (N x) := by
    intro x
    rw [mul_comm (l : WittVector l k), ← WittVector.verschiebung_frobenius]
    ext n
    rw [WittVector.coeff_add_of_disjoint]
    · cases n with
      | zero => simp [hcoeff, WittVector.teichmuller_coeff_zero]
      | succ n =>
        rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n), WittVector.verschiebung_coeff_succ,
          WittVector.coeff_frobenius_charP, hcoeff, hcoeff, zero_add, Function.iterate_succ_apply, pow_succ, pow_mul]
    · intro n
      cases n with
      | zero => right; simp
      | succ n => left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)
  have hdiv : ∀ (n : ℕ) (x : Z), ∃ y : OC l, (x : OC l) - τ (E x) = (l : OC l) ^ n * y := by
    intro n
    induction n with
    | zero => exact fun x => ⟨(x : OC l) - τ (E x), by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := ih (N x)
      refine ⟨y, ?_⟩
      have h1 := hAN x
      have h2 : τ (E x) = τ (WittVector.teichmuller l (A x)) + (l : OC l) * τ (E (N x)) := by
        conv_lhs => rw [hE x]
        rw [map_add, map_mul, map_natCast]
      rw [h2, h1, pow_succ']
      linear_combination (l : OC l) * hy
  intro x hx
  refine ⟨E ⟨x, hx⟩, ?_⟩
  by_contra hne
  have hpos : 0 < ‖((x - τ (E ⟨x, hx⟩) : OC l) : ℂ_[l])‖ :=
    norm_pos_iff.2 fun h => hne (sub_eq_zero.1 (Subtype.ext h)).symm
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (norm_natCast_p_lt_one (p := l))
  obtain ⟨y, hy⟩ := hdiv n ⟨x, hx⟩
  have h1 : ‖((x - τ (E ⟨x, hx⟩) : OC l) : ℂ_[l])‖ ≤ ‖(l : ℂ_[l])‖ ^ n := by
    have hy' : x - τ (E ⟨x, hx⟩) = (l : OC l) ^ n * y := hy
    rw [hy']
    have e : (((l : OC l) ^ n * y : OC l) : ℂ_[l]) = (l : ℂ_[l]) ^ n * (y : ℂ_[l]) := by simp
    rw [e, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (mem_normInteger.1 y.2)
  exact absurd h1 (not_le.2 hn)
end
local notation "hE" => (untilt_epsilon (p := l))
local notation "hZ" => (untilt_frobeniusEquiv_symm_epsilon_ne_one (p := l))
private theorem iC_inj : Function.Injective (DeRhamPotentiallySemistable.DRPst.iC l) :=
  (IsFractionRing.injective (BDeRhamPlus (normInteger ℂ_[l]) l) (BDeRham (normInteger ℂ_[l]) l)).comp
    (ACris.iota_injective (K := ℂ_[l]) (p := l))
private theorem fB_t_unit : IsUnit (fB l (tA l)) :=
  IsLocalization.Away.algebraMap_isUnit (S := ACris.BCris (untilt_epsilon (p := l)))
    (algebraMap (ACris.ACris ℂ_[l] l) (ACris.BCrisPlus ℂ_[l] l) (ACris.periodT (untilt_epsilon (p := l))))
private theorem iC_t_unit : IsUnit (DeRhamPotentiallySemistable.DRPst.iC l (tA l)) := by
  rw [← iB_fB]
  exact fB_t_unit.map _
private theorem tau_teich (r : Res l K) (a : r.k) :
    tau r (WittVector.teichmuller l a) = PreTilt.untilt (r.s a) := by
  rw [tau, RingHom.comp_apply, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller]
private theorem pullback_fin_relation {A F D P : Type*} [CommRing A] [CommRing F] [CommRing D] [CommRing P] (f : A →+* F) (j : F →+* D)
    (i : A →+* D) (q : P →+* D) (hji : ∀ u, j (f u) = i u) {t a W : A} {T : F} {n e L : ℕ} {k : P}
    (hT : f t * T = 1) (hk : j (f a * T ^ n) = q k) (hW : i W = q ((L : P) ^ e * k)) :
    i ((L : A) ^ e * a) = i (t ^ n * W) := by
  have h1 : i a = q k * i t ^ n := by
    rw [← hk, ← hji a, ← hji t, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_comm T, hT, one_pow, mul_one]
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, hW, h1, map_mul, map_pow, map_natCast]
  ring
private theorem fin2 {A C : Type*} [CommRing A] [CommRing C] (c : A →+* C) {t a W : A} {x : C} {n e L : ℕ}
    (ut : IsUnit (c t ^ n)) (hna : c t ^ n * x = c a) (hA : (L : A) ^ e * a = t ^ n * W) :
    (L : C) ^ e * x = c W := by
  apply ut.mul_left_cancel
  calc c t ^ n * ((L : C) ^ e * x) = (L : C) ^ e * (c t ^ n * x) := by ring
    _ = c ((L : A) ^ e * a) := by rw [hna, map_mul, map_pow, map_natCast]
    _ = c (t ^ n * W) := by rw [hA]
    _ = c t ^ n * c W := by rw [map_mul, map_pow]
private theorem fix_aux {A F : Type*} [CommRing A] [CommRing F] (f : A →+* F) (G : F →+* F) (s : A →+* A)
    {t a : A} {T : F} {n : ℕ} (hG : ∀ u, G (f u) = f (s u)) (hT : f t * T = 1)
    (I1 : s a * t ^ n = a * s t ^ n) : G (f a * T ^ n) = f a * T ^ n := by
  have hs : f (s t) * G T = 1 := by
    rw [← hG, ← map_mul, hT, map_one]
  have I2 := congrArg f I1
  simp only [map_mul, map_pow] at I2
  rw [map_mul, map_pow, hG]
  calc f (s a) * G T ^ n = f (s a) * G T ^ n * (f t * T) ^ n := by rw [hT, one_pow, mul_one]
    _ = (f (s a) * f t ^ n) * (G T ^ n * T ^ n) := by rw [mul_pow]; ring
    _ = f a * f (s t) ^ n * (G T ^ n * T ^ n) := by rw [I2]
    _ = f a * T ^ n * (f (s t) * G T) ^ n := by rw [mul_pow]; ring
    _ = f a * T ^ n := by rw [hs, one_pow, mul_one]
private theorem hK [FiniteDimensional ℚ_[l] K] (r : Res l K) {k : PadicAlgCl l} (hk : k ∈ maxUnramified l K) (h1 : ‖k‖ ≤ 1) :
    ∃ w : WittVector l r.k, DeRhamPotentiallySemistable.DRPst.iC l (r.w w) =
      algebraMap (BDeRhamPlus (normInteger ℂ_[l]) l) (BDeRham (normInteger ℂ_[l]) l) (algClToBdR l k) := by
  let Z : Set (OC l) := {x | ∃ k ∈ maxUnramified l K, (x : ℂ_[l]) = clToC l k}
  have hstep : ∀ x ∈ Z, ∃ (a : r.k) (x' : OC l), x' ∈ Z ∧
      x = tau r (WittVector.teichmuller l a) + (l : OC l) * x' := by
    rintro x ⟨k, hk, hx⟩
    have hk1 : ‖k‖ ≤ 1 := by
      rw [← norm_clToC, ← hx]
      exact mem_normInteger.1 x.2
    have hkK : k ∈ K := (mem_maxUnramified.1 hk).1
    let xo : OK l K := ⟨⟨k, hkK⟩, mem_normInteger.2 hk1⟩
    obtain ⟨k₀, hk₀, -, hk₀τ⟩ := hT r (WittVector.teichmuller l (r.ρ xo))
    rw [tau_teich] at hk₀τ
    have hlt : ‖k - k₀‖ < 1 := by
      have h2 := r.hs xo
      rw [coe_sub_oc, ← hk₀τ] at h2
      have e : ((okToOC l K xo : OC l) : ℂ_[l]) = clToC l k := rfl
      rw [e, ← map_sub, norm_clToC, norm_sub_rev] at h2
      exact h2
    have hy : k - k₀ ∈ maxUnramified l K := sub_mem hk hk₀
    have hl0 : (l : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hy' : (k - k₀) / (l : PadicAlgCl l) ∈ maxUnramified l K := div_mem hy (natCast_mem _ l)
    have hn : ‖(k - k₀) / (l : PadicAlgCl l)‖ ≤ 1 := by
      by_cases h0 : k - k₀ = 0
      · simp [h0]
      obtain ⟨D, hD⟩ := ACris.exists_norm_eq_zpow_maxUnramified (K := K) (x := ⟨k - k₀, hy⟩)
        (fun h => h0 (congrArg Subtype.val h))
      have hD' : ‖k - k₀‖ = ‖(l : PadicAlgCl l)‖ ^ D := hD
      have hlpos := ACris.norm_p_algCl_pos (p := l)
      have hl1 : ‖(l : PadicAlgCl l)‖ < 1 := norm_natCast_p_algCl_lt_one
      have hD1 : 1 ≤ D := by
        by_contra hcon
        have h3 : D ≤ 0 := by omega
        have h4 : 1 ≤ ‖(l : PadicAlgCl l)‖ ^ D := one_le_zpow_of_nonpos₀ hlpos hl1.le h3
        rw [hD'] at hlt
        linarith
      rw [norm_div, hD', div_le_one hlpos]
      calc ‖(l : PadicAlgCl l)‖ ^ D ≤ ‖(l : PadicAlgCl l)‖ ^ (1 : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ hlpos hl1.le hD1
        _ = ‖(l : PadicAlgCl l)‖ := zpow_one _
    refine ⟨r.ρ xo, ⟨clToC l ((k - k₀) / (l : PadicAlgCl l)), mem_normInteger.2 (by rw [norm_clToC]; exact hn)⟩,
      ⟨_, hy', rfl⟩, ?_⟩
    apply Subtype.ext
    rw [tau_teich]
    change (x : ℂ_[l]) = ((PreTilt.untilt (r.s (r.ρ xo)) : OC l) : ℂ_[l]) +
      (l : ℂ_[l]) * clToC l ((k - k₀) / (l : PadicAlgCl l))
    rw [hx, ← hk₀τ, ← map_natCast (clToC l) l, ← map_mul, ← map_add]
    congr 1
    field_simp
    ring
  have hx : (⟨clToC l k, mem_normInteger.2 (by rw [norm_clToC]; exact h1)⟩ : OC l) ∈ Z := ⟨k, hk, rfl⟩
  obtain ⟨w, hw⟩ := wexp (tau r) Z hstep _ hx
  obtain ⟨k₁, -, h2, h3⟩ := hT r w
  rw [hw] at h3
  have e : k₁ = k := (clToC l).injective h3
  exact ⟨w, e ▸ h2⟩
private theorem mainC [FiniteDimensional ℚ_[l] K] (B₀ : PB l K) (r : Res l K) : InvC B₀ r := by
  refine ⟨fun g w => galCris_w r _ w, fun x hx => ?_⟩
  have hcinj : ∀ u v : Acris l, B₀.c u = B₀.c v → u = v := by
    intro u v h
    obtain ⟨m, hm⟩ := B₀.ker (u - v) (by rw [map_sub, h, sub_self])
    have h1 := congrArg (DeRhamPotentiallySemistable.DRPst.iC l) hm
    rw [map_mul, map_pow, map_zero] at h1
    have h2 := ((iC_t_unit.pow m).mul_right_eq_zero).1 h1
    rw [map_sub, sub_eq_zero] at h2
    exact iC_inj h2
  obtain ⟨n, a, hna⟩ := B₀.loc x
  obtain ⟨T, hT1⟩ := fB_t_unit (l := l) |>.exists_right_inv
  have hy : ∀ σ : Gal(PadicAlgCl l/K), ACris.galB hE σ (fB l a * T ^ n) = fB l a * T ^ n := by
    intro σ
    have hσ : IntermediateField.fixingSubgroupEquiv K ((IntermediateField.fixingSubgroupEquiv K).symm σ) = σ :=
      MulEquiv.apply_symm_apply _ σ
    have hsc : ∀ u, B₀.σ ((IntermediateField.fixingSubgroupEquiv K).symm σ) (B₀.c u) = B₀.c (ACris.galCris σ u) := by
      intro u
      rw [B₀.σ_c, galA, hσ]
    have hg := hx ((IntermediateField.fixingSubgroupEquiv K).symm σ)
    refine fix_aux (fB l) (ACris.galB hE σ) (ACris.galCris σ) (galB_fB σ) hT1 (hcinj _ _ ?_)
    have h1 := congrArg (B₀.σ ((IntermediateField.fixingSubgroupEquiv K).symm σ)) hna
    rw [map_mul, map_pow, hg, hsc, hsc] at h1
    rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← hna]
    ring
  obtain ⟨k, hk, hky⟩ := ACris.bCris_fixed_mem_maxUnramified hE hZ (K := K) _ hy
  obtain ⟨e, he⟩ : ∃ e : ℕ, ‖(l : PadicAlgCl l) ^ e * k‖ ≤ 1 := by
    have hl1 : ‖(l : PadicAlgCl l)‖ < 1 := norm_natCast_p_algCl_lt_one
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (show 0 < (‖k‖ + 1)⁻¹ by positivity) hl1
    refine ⟨e, ?_⟩
    rw [norm_mul, norm_pow]
    have h1 : 0 < ‖k‖ + 1 := by positivity
    calc ‖(l : PadicAlgCl l)‖ ^ e * ‖k‖ ≤ (‖k‖ + 1)⁻¹ * (‖k‖ + 1) :=
          mul_le_mul he.le (by linarith) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ h1.ne'
  obtain ⟨w, hw⟩ := hK r (mul_mem (pow_mem (natCast_mem _ l) e) hk) he
  refine ⟨e, w, ?_⟩
  have hA : (l : Acris l) ^ e * a = tA l ^ n * r.w w :=
    iC_inj (pullback_fin_relation (fB l) (ACris.iotaB hE hZ) (DeRhamPotentiallySemistable.DRPst.iC l)
      ((algebraMap (BDeRhamPlus (normInteger ℂ_[l]) l) (BDeRham (normInteger ℂ_[l]) l)).comp (algClToBdR l : PadicAlgCl l →+* BDeRhamPlus (normInteger ℂ_[l]) l))
      iB_fB hT1 hky hw)
  exact fin2 B₀.c (B₀.t_unit.pow n) hna hA
end UpperTheory.Ru.crystallineComparison.PBI
end
end

set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison GroundTheory.PAdicHodge
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (B₀ : PB l K) (r : Res l K), InvC B₀ r :=
  fun _ _ _ _ B₀ r => UpperTheory.Ru.crystallineComparison.PBI.mainC B₀ r
end UpperTheory.Ru.crystallineComparison
