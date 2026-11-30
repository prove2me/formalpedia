-- Prove2me | solution 1 for Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.hecke_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:56.171134+00:00
-- url     : https://prove2.me/submissions/18f593c1-40ac-423b-a34e-0d591774bc91

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Theorems.hex_19.hex_36.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_heckeEig_eq
import Theorems.hex_35.hex_eb.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_eigSpan
import Theorems.hex_c2.hex_76.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_len_le
import Theorems.hex_a2.hex_ed.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_length_ccAt
import Theorems.hex_f8.hex_e3.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_vcc_ne_top
import Theorems.hex_ca.hex_31.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_addVal_int
import Theorems.hex_ef.hex_5f.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_baseChange_latIn
import Theorems.hex_67.hex_89.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_span_latIn
import Theorems.hex_14.hex_1c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_fg_latIn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8c.hex_45.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_length_quot_span
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_12.hex_81.Thm_Formalism_NG_etaBound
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Module IsDiscreteValuationRing Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.TruncatedSeriesCountingIdentities
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
open Formalism.NG Formalism.NG.QuotientPowerLengths
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type} [Fintype X]
  {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M)
namespace Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
theorem _root_.solution [IsLocalRing T] (l : ℕ) [Fact l.Prime]
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y) (Z Z' : Finset X) (hZ' : Z' ⊆ Z)
    (α : Module.End O M) (A : ℤ) (hA : A ≠ 0) (hcomm : ∀ f : T, α * act f = act f * α)
    (h1 : ∀ x ∈ Z', ∀ u ∈ heckeEig T act x,
      α.baseChange (FractionRing O) u = (A : FractionRing O) • u)
    (h0 : ∀ x ∈ Z, x ∉ Z' → ∀ u ∈ heckeEig T act x, α.baseChange (FractionRing O) u = 0) :
    lenUnit (O := O) l
        (↥((latIn O M ⊔ (⨆ x ∈ (Z' : Set X)ᶜ, heckeEig T act x).restrictScalars O) ⊓
            (⨆ x ∈ (Z' : Set X), heckeEig T act x).restrictScalars O) ⧸
          (latIn O M ⊓ (⨆ x ∈ (Z' : Set X), heckeEig T act x).restrictScalars O).comap
            ((latIn O M ⊔ (⨆ x ∈ (Z' : Set X)ᶜ, heckeEig T act x).restrictScalars O) ⊓
              (⨆ x ∈ (Z' : Set X), heckeEig T act x).restrictScalars O).subtype) ≤
      ∑ π ∈ Z', (heckeMult T act π : ℚ) *
        (lenUnit (O := O) l (O ⧸ ccAt T Z π) + padicValInt l A) := by
  by_cases he : (Module.length O (O ⧸ Ideal.span {(l : O)})).toNat = 0
  · simp only [lenUnit, he, Nat.cast_zero, div_zero, zero_add]
    exact Finset.sum_nonneg fun π _ => by positivity
  have heO : Module.length O (O ⧸ Ideal.span {(l : O)}) = addVal O (l : O) :=
    IdempotentNormalFormsLenFacts.length_quot_span _
  obtain ⟨e, hee⟩ : ∃ e : ℕ, addVal O (l : O) = (e : ℕ∞) := by
    rw [heO] at he
    exact ⟨(addVal O (l : O)).toNat, (ENat.natCast_toNat (fun h => he (by rw [h]; rfl))).symm⟩
  have he0 : e ≠ 0 := by
    rw [heO, hee] at he
    simpa using he
  have hlu : ¬ IsUnit (l : O) := by
    intro h
    rw [addVal_eq_zero_iff.mpr h] at hee
    exact he0 (by exact_mod_cast hee.symm)
  have hcore := etaBound O X T hsep (TensorProduct O (FractionRing O) M) (actK T act).toRingHom
    (eigSpan T act hsep) (latIn O M) fg_latIn span_latIn
    (fun f v hv => baseChange_latIn (act f) v hv) Z Z' hZ' (α.baseChange (FractionRing O)) A
    (baseChange_latIn α)
    (fun f => by
      show Module.End.baseChangeHom O (FractionRing O) M α *
          Module.End.baseChangeHom O (FractionRing O) M (act f) =
        Module.End.baseChangeHom O (FractionRing O) M (act f) *
          Module.End.baseChangeHom O (FractionRing O) M α
      rw [← map_mul, ← map_mul, hcomm f])
    (fun x hx v hv => h1 x hx v (by rw [heckeEig_eq]; exact hv))
    (fun x hx hx' v hv => h0 x hx hx' v (by rw [heckeEig_eq]; exact hv))
    (fun x => vcc T (Z : Set X) x) (fun x _ => le_rfl)
  have hlen := (len_le T act hsep (latIn O M) Z').trans hcore
  have hE : heckeEig T act = Vx T (actK T act).toRingHom := funext (heckeEig_eq T act)
  simp only [heckeMult, lenUnit, length_ccAt, heO, hee, ENat.toNat_natCast]
  rw [hE]
  rw [addVal_int l hlu A hA, hee] at hlen
  have hfin : ∀ π ∈ Z', vcc T (Z : Set X) π = ((vcc T (Z : Set X) π).toNat : ℕ∞) :=
    fun π hπ => (ENat.natCast_toNat (vcc_ne_top T hsep Z π (hZ' hπ))).symm
  have hsum : ∑ x ∈ Z', (Module.finrank (FractionRing O) (Vx T (actK T act).toRingHom x) : ℕ∞) *
        (vcc T (Z : Set X) x + (padicValInt l A : ℕ∞) * (e : ℕ∞)) =
      ((∑ x ∈ Z', Module.finrank (FractionRing O) (Vx T (actK T act).toRingHom x) *
        ((vcc T (Z : Set X) x).toNat + padicValInt l A * e) : ℕ) : ℕ∞) := by
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hfin x hx]
  rw [hsum] at hlen
  have hnat := ENat.toNat_le_of_le_natCast hlen
  have heq : (0 : ℚ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
  rw [div_le_iff₀ heq, Finset.sum_mul]
  refine (Nat.cast_le (α := ℚ).mpr hnat).trans (le_of_eq ?_)
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
end Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br
