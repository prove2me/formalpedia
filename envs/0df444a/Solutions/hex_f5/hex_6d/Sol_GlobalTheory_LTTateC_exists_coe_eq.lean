-- Prove2me | solution 1 for GlobalTheory.LTTateC.exists_coe_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:12.99709+00:00
-- url     : https://prove2.me/submissions/3cb4e0b9-ea9e-4c28-aaa8-66db10e0f305

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_74.hex_92.Thm_GlobalTheory_LTTateC_mem_range_of_hasSum_zero
import Theorems.hex_47.hex_9d.Thm_GlobalTheory_LTTateC_norm_lt_one
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_05.hex_e9.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_sub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_Decompl_Near_sub
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_d4.hex_c8.Thm_GlobalTheory_ExpImage_Lifts_sub
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup GlobalTheory.LTTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTateC
theorem _root_.solution (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {F : PowerSeries ↥(OL K)}
    (hF : IsLubinTateSeries π F) {v : ℕ → OC l}
    (hS : ∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i F) * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l]))
    (h0 : v 0 = 0) (n : ℕ) : ∃ z : Om l, (z : ℂ_[l]) = v n := by
  induction n with
  | zero => exact ⟨0, by rw [h0]; rfl⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    have hz1 : ‖z‖ < 1 := by
      rw [← PadicComplex.norm_extends l z, hz]
      exact norm_lt_one K hπ hF hS h0 n
    haveI := K.2
    haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {z}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
    let L : FinExt l := ⟨K.1 ⊔ IntermediateField.adjoin ℚ_[l] {z}, inferInstance⟩
    have hKL : K.1 ≤ L.1 := le_sup_left
    have hzL : z ∈ L.1 := (le_sup_right : _ ≤ L.1) (IntermediateField.mem_adjoin_simple_self _ z)
    let r : ↥(OL K) →+* ↥(OL L) :=
      ((IntermediateField.inclusion hKL).toRingHom.comp (OL K).val.toRingHom).codRestrict (OL L) fun x =>
        (mem_OL L _).2 ((mem_OL K _).1 x.2)
    let z' : ↥(OL L) := ⟨⟨z, hzL⟩, (mem_OL L _).2 hz1.le⟩
    have hq : 1 < Nat.card (IsLocalRing.ResidueField ↥(OL K)) := Finite.one_lt_card
    refine mem_range_of_hasSum_zero L (PowerSeries.map r F - PowerSeries.C z')
      (Nat.card (IsLocalRing.ResidueField ↥(OL K))) ?_ (norm_lt_one K hπ hF hS h0 (n + 1)) ?_
    · rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C, if_neg (by omega), sub_zero]
      refine IsUnit.map r ?_
      have h := hF.dvd_coeff_sub (Nat.card (IsLocalRing.ResidueField ↥(OL K)))
      rw [map_sub, PowerSeries.coeff_X_pow, if_pos rfl] at h
      by_contra hu
      have h1 : PowerSeries.coeff (Nat.card (IsLocalRing.ResidueField ↥(OL K))) F - 1 ∈
          IsLocalRing.maximalIdeal ↥(OL K) := by
        obtain ⟨c, hc⟩ := h
        rw [hc]
        exact Ideal.mul_mem_right _ _ hπ.not_isUnit
      have h2 := Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hu) h1
      rw [sub_sub_cancel] at h2
      exact h2 isUnit_one
    · have h := (hS n).sub (hasSum_ite_eq 0 (v n : ℂ_[l]))
      rw [sub_self] at h
      refine (congrArg (HasSum · 0) (funext fun i => ?_)).mpr h
      rw [map_sub, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C, sub_mul]
      congr 1
      split_ifs with hi
      · rw [hi, pow_zero, mul_one, ← hz]; rfl
      · rw [map_zero, zero_mul]
end GlobalTheory.LTTateC
