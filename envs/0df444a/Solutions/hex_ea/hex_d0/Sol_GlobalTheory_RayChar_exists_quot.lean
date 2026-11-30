-- Prove2me | solution 1 for GlobalTheory.RayChar.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:08.891712+00:00
-- url     : https://prove2.me/submissions/76125cf2-833d-4d92-beab-52c0e99004e0

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_c2.hex_92.Thm_GlobalTheory_RayChar_ex_eq_zero_iff
import Theorems.hex_05.hex_03.Thm_GlobalTheory_RayChar_exp_ex_le_one
import Theorems.hex_b1.hex_e9.Thm_GlobalTheory_RayChar_ex_mul
import Theorems.hex_04.hex_d0.Thm_P2M_GlobalTheory_RayChar_at__le_one_a2f299eb20de
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_RayChar_mem_iff_at
import Theorems.hex_58.hex_df.Thm_P2M_GlobalTheory_RayChar_at__sub_one_114e35453150
import Theorems.hex_c9.hex_b4.Thm_GlobalTheory_RayChar_cmp_diag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_1e.Thm_GlobalTheory_AdicValuationCountFactors_valuation_eq_exp_neg_count
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.RayChar
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} (hm : 𝔪 ≠ ⊥) (k : Eˣ) (hk : diagUnits E k ∈ congrIdl 𝔪) :
    ∃ α β : 𝓞 E, β ≠ 0 ∧ α - 1 ∈ 𝔪 ∧ β - 1 ∈ 𝔪 ∧ (k : E) * β = α := by
  classical
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (k : E)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdE : algebraMap (𝓞 E) E d ≠ 0 := by simpa using hd0
  by_cases ht : 𝔪 = ⊤
  · exact ⟨c, d, hd0, ht ▸ Submodule.mem_top, ht ▸ Submodule.mem_top, by rw [← hcd]; exact div_mul_cancel₀ _ hdE⟩
  have hD : Ideal.span {d} ≠ ⊥ := by simpa using hd0
  have hI : 𝔪 * Ideal.span {d} ≠ ⊥ := mul_ne_zero hm hD
  let g : ∀ v : HeightOneSpectrum (𝓞 E), v.adicCompletion E := fun v => if v.asIdeal ∣ 𝔪 then 1 else 0
  have hg : ∀ v, Valued.v (g v) ≤ 1 := fun v => by
    by_cases hv : v.asIdeal ∣ 𝔪 <;> simp [g, hv]
  obtain ⟨β, hβ⟩ := exists_sub_mem_adelicIdeal_of_integral (K := E) (FractionalIdeal.coeIdeal_ne_zero.2 hI)
    (a := ⟨g, Filter.Eventually.of_forall hg⟩) hg
  rw [mem_adelicIdeal_iff (FractionalIdeal.coeIdeal_ne_zero.2 hI)] at hβ
  have hβ' : ∀ v, Valued.v (g v - at' v β) ≤ exp (-(ex 𝔪 v + ex (Ideal.span {d}) v)) := fun v => by
    rw [← ex_mul hm hD]; exact hβ v
  have h1 : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 → Valued.v (at' v β - 1) ≤ exp (-ex 𝔪 v) := fun v hv => by
    have := hβ' v
    simp only [g, if_pos hv] at this
    rw [Valuation.map_sub_swap, neg_add, exp_add] at this
    exact this.trans (mul_le_of_le_one_right' (exp_ex_le_one _ v))
  have hint : ∀ v : HeightOneSpectrum (𝓞 E), v.valuation E ((k : E) * β) ≤ 1 := fun v => by
    rw [← valued_algebraMap, map_mul, map_mul]
    by_cases hv : v.asIdeal ∣ 𝔪
    · rw [show Valued.v (algebraMap E (v.adicCompletion E) (k : E)) = 1 from (hk v hv).1, one_mul]
      exact at'_le_one v β
    · have := hβ' v
      simp only [g, if_neg hv] at this
      rw [zero_sub, Valuation.map_neg, (ex_eq_zero_iff hm v).2 hv, zero_add, ex,
        FractionalIdeal.coeIdeal_span_singleton, ← valuation_eq_exp_neg_count v hdE, ← valued_algebraMap] at this
      refine (mul_le_mul_right this _).trans ?_
      rw [← map_mul, ← map_mul, ← hcd, div_mul_cancel₀ _ hdE]
      exact at'_le_one v c
  obtain ⟨α, hα⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E _ hint
  have hβ1 : β - 1 ∈ 𝔪 := (mem_iff_at hm _).2 fun v hv => by rw [at'_sub_one]; exact h1 v hv
  refine ⟨α, β, ?_, (mem_iff_at hm _).2 fun v hv => ?_, hβ1, hα.symm⟩
  · rintro rfl
    exact ht ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.neg_mem hβ1))
  · have e : at' v (α - 1) = cmp (diagUnits E k) v * (at' v β - 1) + (cmp (diagUnits E k) v - 1) := by
      rw [at'_sub_one, at', hα, map_mul, cmp_diag]; ring_nf
    rw [e]
    exact Valuation.map_add_le _ (by rw [map_mul, (hk v hv).1, one_mul]; exact h1 v hv) (hk v hv).2
end GlobalTheory.RayChar
