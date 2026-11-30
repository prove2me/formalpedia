-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal.quad_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:50.616734+00:00
-- url     : https://prove2.me/submissions/bc9c826c-6c84-4d43-ab4a-f286f501004e

import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_a9.hex_7c.Def_ReciprocityTheory_ReductiveGroups_Models_FiniteGeneration_FiniteGenerationProofs_SolveV
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAddFin
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
import Theorems.hex_38.hex_cf.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAVal_degree_eq_two
import Theorems.hex_f2.hex_62.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAVal_coeff_XX
import Theorems.hex_6a.hex_70.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAVal_single_add_single_at
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
variable {S : Type} [CommRing S] {N : ℕ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
theorem _root_.solution (q : MvPowerSeries (Fin 1 × Fin N) S) (hq0 : constantCoeff q = 0)
    (hq2 : ∀ m, coeff m q ≠ 0 → m.degree = 2) :
    q = ∑ i, ∑ j, C (qβ q i j) * X ((0 : Fin 1), i) * X ((0 : Fin 1), j) := by
  classical
  ext e
  rw [map_sum]
  simp only [map_sum, mul_assoc, coeff_C_mul, coeff_XX]
  by_cases hdeg : e.degree = 2
  · obtain ⟨s, t, hst⟩ := degree_eq_two e hdeg
    obtain ⟨o1, p⟩ := s
    obtain ⟨o2, p'⟩ := t
    have h1 : o1 = 0 := Subsingleton.elim _ _
    have h2 : o2 = 0 := Subsingleton.elim _ _
    subst h1 h2

    obtain ⟨a, b, hab, hee⟩ : ∃ a b : Fin N, a ≤ b ∧
        e = Finsupp.single ((0 : Fin 1), a) 1 + Finsupp.single ((0 : Fin 1), b) 1 := by
      rcases le_total p p' with h | h
      · exact ⟨p, p', h, hst⟩
      · exact ⟨p', p, h, by rw [hst, add_comm]⟩
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [if_pos hee, mul_one, qβ, if_pos hab, ← hee]
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        have := congrArg (fun f => f ((0 : Fin 1), b)) (hee.symm.trans h)
        simp only [single_add_single_at, Prod.mk.injEq, true_and] at this
        split_ifs at this <;> simp_all
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : e = Finsupp.single ((0 : Fin 1), i) 1 + Finsupp.single ((0 : Fin 1), j) 1
      · have hi' := congrArg (fun f => f ((0 : Fin 1), i)) (hee.symm.trans h)
        have hj' := congrArg (fun f => f ((0 : Fin 1), j)) (hee.symm.trans h)
        simp only [single_add_single_at] at hi' hj'
        have hbi : b = i := by
          by_contra hb
          simp [Ne.symm hi, hb] at hi'
          split_ifs at hi' <;> omega
        subst hbi
        have haj : a = j := by
          by_contra ha
          split_ifs at hj' <;> simp_all
        subst haj
        have hlt : ¬ b ≤ a := fun h' => hi (le_antisymm h' hab)
        rw [qβ, if_neg hlt, zero_mul]
      · rw [if_neg h, mul_zero]
    · simp
  · have hz : coeff e q = 0 := by
      by_contra h
      exact hdeg (hq2 e h)
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, mul_zero]
    rintro rfl
    apply hdeg
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
end Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
