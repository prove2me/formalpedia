-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.tMapD_Eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:39.542411+00:00
-- url     : https://prove2.me/submissions/c78fc026-8c1d-44c3-bb5e-da5f2a74e53d

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Theorems.hex_06.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_coefX_sub
import Theorems.hex_d5.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cJd_eq
import Theorems.hex_66.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_coefX_cp
import Theorems.hex_cb.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_hasDeriv
import Theorems.hex_6c.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tensVd_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds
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
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
    {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hE : IsDerivedOn ε σ D E) {x₀ g : Mat k r}
    (hx₀ : Formalism.REAL.inUJ ε x₀) (hg : Formalism.REAL.inUJ ε g)
    (x₁ : Fin (2 * r + k + 1) → ℂ) (w : H) (f : Fin (2 * r + k + 1) → D) (a b : Fin (2 * r + k + 1)) :
    Formalism.REAL.Eab ε a b (tMapD σ x₁ x₀ w (fun c => (f c : H))) g =
      tMapD σ x₁ x₀ w (fun c => ((LemK.tensVd E a b f c : D) : H)) g := by
  rw [Formalism.REAL.lie_derivative_def]
  unfold Formalism.REAL.Rd
  rw [(tMapD_hasDeriv hσ hE hx₀ hg (Formalism.REAL.real_part_single_mem ε a b) x₁ w f).deriv,
    (tMapD_hasDeriv hσ hE hx₀ hg (Formalism.REAL.imaginary_part_single_mem ε a b) x₁ w f).deriv]
  set y := (Formalism.REAL.Jm ε * gᴴ * Formalism.REAL.Jm ε) *ᵥ x₁ with hy
  have hZ := (Formalism.REAL.complex_parts_mem_lie_algebra_holds _ ε (Matrix.single a b (1 : ℂ))).2.2.1
  set X1 := Formalism.REAL.cpart1 ε (Matrix.single a b (1 : ℂ))
  set X2 := Formalism.REAL.cpart2 ε (Matrix.single a b (1 : ℂ))
  have hyb : cJd x₁ (Pi.single b 1) g = y b := by
    rw [cJd_eq x₁ _ hg, cL, hy, single_dotProduct, one_mul]
  have hL : ∀ c, (-(Pi.single c 1 ⬝ᵥ (X1 *ᵥ y)) * coefX σ x₀ w (f c : H) g +
        cJd x₁ (Pi.single c 1) g * coefX σ x₀ w ((actM E X1 (f c) : D) : H) g) +
      Complex.I * (-(Pi.single c 1 ⬝ᵥ (X2 *ᵥ y)) * coefX σ x₀ w (f c : H) g +
        cJd x₁ (Pi.single c 1) g * coefX σ x₀ w ((actM E X2 (f c) : D) : H) g) =
      cJd x₁ (Pi.single c 1) g * coefX σ x₀ w ((E a b (f c) : D) : H) g -
        (if c = a then y b * coefX σ x₀ w (f a : H) g else 0) := by
    intro c
    rw [← coefX_cp σ E x₀ g w (f c) a b]
    have e1 : Pi.single c 1 ⬝ᵥ (X1 *ᵥ y) + Complex.I * (Pi.single c 1 ⬝ᵥ (X2 *ᵥ y)) =
        if c = a then y b else 0 := by
      have h3 : X1 *ᵥ y + Complex.I • (X2 *ᵥ y) = (Matrix.single a b (1 : ℂ)) *ᵥ y := by
        rw [hZ, Matrix.add_mulVec, Matrix.smul_mulVec]
      calc Pi.single c 1 ⬝ᵥ (X1 *ᵥ y) + Complex.I * (Pi.single c 1 ⬝ᵥ (X2 *ᵥ y)) =
            Pi.single c 1 ⬝ᵥ (X1 *ᵥ y + Complex.I • (X2 *ᵥ y)) := by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        _ = Pi.single c 1 ⬝ᵥ ((Matrix.single a b (1 : ℂ)) *ᵥ y) := by rw [h3]
        _ = _ := ?_
      rw [single_dotProduct, one_mul]
      by_cases h : c = a
      · subst h; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, h, Ne.symm h]
    have e2 : (if c = a then y b * coefX σ x₀ w (f a : H) g else 0) =
        (if c = a then y b else 0) * coefX σ x₀ w (f c : H) g := by
      by_cases h : c = a
      · subst h; simp
      · simp [h]
    rw [e2, ← e1]
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun c _ => hL c),
    Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a]
  simp only [Finset.mem_univ, if_true]
  unfold tMapD
  have hR : ∀ c, cJd x₁ (Pi.single c 1) g * coefX σ x₀ w ((LemK.tensVd E a b f c : D) : H) g =
      cJd x₁ (Pi.single c 1) g * coefX σ x₀ w ((E a b (f c) : D) : H) g -
        (if c = b then cJd x₁ (Pi.single b 1) g * coefX σ x₀ w (f a : H) g else 0) := by
    intro c
    rw [tensVd_apply]
    by_cases h : c = b
    · subst h; simp [coefX_sub, mul_sub]
    · simp [h]
  rw [Finset.sum_congr rfl (fun c _ => hR c), Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b]
  simp only [Finset.mem_univ, if_true, hyb]
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
