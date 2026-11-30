-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.integrable_bet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:59.050239+00:00
-- url     : https://prove2.me/submissions/489200a1-5ad2-4ac1-8326-829cd3fbed3a

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Theorems.hex_76.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_sP
import Theorems.hex_db.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_pow_mul_le
import Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_bet_nonneg
import Theorems.hex_39.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_AB_nonneg
import Theorems.hex_dc.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_gnLower_of
import Theorems.hex_8d.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_measurable_bet_Gm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d3.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_lintegral_S_pow_AB
import Theorems.hex_8d.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_measurable_pow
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
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
theorem _root_.solution (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) {x : Mt k r}
    (hx : (Matrix.of x : Mat k r) ∈ GV k r) : Integrable (fun p => bet (Gm p x)) (D.μW.prod D.μN) := by
  haveI : IsFiniteMeasureOnCompacts D.μW := ⟨fun K hK => D.haarW.finite_compact K hK⟩
  haveI : IsFiniteMeasureOnCompacts D.μN := ⟨fun K hK => D.haarN.finite_compact K hK⟩
  have hGL : GNLower := gnLower_of h
  have hfin := ReciprocityTheory.ChartRestriction.DS.Mult1.bc_lintegral_S_pow_AB h D hD.μW_eq
  have hmeasB : Measurable (fun p : Mt k r × Mt k r =>
      ReciprocityTheory.ChartRestriction.DS.Mult1.bcPow (k := k) (r := r) (AB k r) (mulM (p.2, p.1))) :=
    (ReciprocityTheory.ChartRestriction.DS.Mult1.bc_measurable_pow (k := k) (r := r) (AB k r)).comp measurable_sP
  have hgi : Integrable (fun p : Mt k r × Mt k r =>
      (ReciprocityTheory.ChartRestriction.DS.Mult1.bcPow (k := k) (r := r) (AB k r) (mulM (p.2, p.1))).toReal)
      (D.μW.prod D.μN) :=
    integrable_toReal_of_lintegral_ne_top hmeasB.aemeasurable hfin.ne
  have hmul : ∀ u ∈ GV k r, ∀ v ∈ GV k r, u * v ∈ GV k r := by
    intro u hu v hv
    have hu' : uᴴ * Hpk k r * u = Hpk k r := hu
    have hv' : vᴴ * Hpk k r * v = Hpk k r := hv
    show (u * v)ᴴ * Hpk k r * (u * v) = Hpk k r
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc] at hu' hv' ⊢
    rw [← Matrix.mul_assoc (Hpk k r) u v, ← Matrix.mul_assoc uᴴ (Hpk k r * u) v, hu', hv']
  have hW0 : D.μW {y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z}ᶜ = 0 := D.haarW.conc
  have hN0 : D.μN {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r}ᶜ = 0 := D.haarN.conc
  have hae : ∀ᵐ p ∂(D.μW.prod D.μN), (Matrix.of p.1 : Mat k r) ∈ UWset k r D.z ∧
      (Matrix.of p.2 : Mat k r) ∈ Nset k r := by
    rw [ae_iff]
    refine measure_mono_null (t := ({y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z}ᶜ ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r}ᶜ)) ?_ ?_
    · intro p hp
      simp only [Set.mem_setOf_eq, not_and_or] at hp
      rcases hp with hp | hp
      · exact Or.inl ⟨hp, Set.mem_univ _⟩
      · exact Or.inr ⟨Set.mem_univ _, hp⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hW0, zero_mul]
      · rw [Measure.prod_prod, hN0, mul_zero]
  refine Integrable.mono' (hgi.const_mul (gN (Matrix.of x : Mat k r)⁻¹ ^ AB k r))
    (measurable_bet_Gm x).aestronglyMeasurable ?_
  filter_upwards [hae] with p hp
  have hg : (Matrix.of (mulM (p.2, p.1)) : Mat k r) ∈ GV k r := hmul _ hp.2.1 _ hp.1.1
  have hle := pow_mul_le hGL hg hx (AB_nonneg k r)
  rw [Real.norm_of_nonneg (bet_nonneg _)]
  unfold ReciprocityTheory.ChartRestriction.DS.Mult1.bcPow
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by unfold gN; exact Real.sqrt_nonneg _) _)]
  exact hle
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
