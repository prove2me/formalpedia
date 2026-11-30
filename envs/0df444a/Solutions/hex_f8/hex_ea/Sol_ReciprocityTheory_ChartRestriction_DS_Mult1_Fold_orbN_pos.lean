-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.orbN_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:51:04.779687+00:00
-- url     : https://prove2.me/submissions/6840cb3e-ed67-40f4-af76-91231564d4a8

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_bet_nonneg
import Theorems.hex_dc.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_gnLower_of
import Theorems.hex_d0.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_integrable_bet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
theorem _root_.solution (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) {x : Mt k r}
    (hx : (Matrix.of x : Mat k r) ∈ GV k r) : 0 < orbN D x := by
  haveI : IsFiniteMeasureOnCompacts D.μW := ⟨fun K hK => D.haarW.finite_compact K hK⟩
  haveI : IsFiniteMeasureOnCompacts D.μN := ⟨fun K hK => D.haarN.finite_compact K hK⟩
  have hGL : GNLower := gnLower_of h
  have hint := integrable_bet h D hD hx
  have hmul : ∀ u ∈ GV k r, ∀ v ∈ GV k r, u * v ∈ GV k r := by
    intro u hu v hv
    have hu' : uᴴ * Hpk k r * u = Hpk k r := hu
    have hv' : vᴴ * Hpk k r * v = Hpk k r := hv
    show (u * v)ᴴ * Hpk k r * (u * v) = Hpk k r
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc] at hu' hv' ⊢
    rw [← Matrix.mul_assoc (Hpk k r) u v, ← Matrix.mul_assoc uᴴ (Hpk k r * u) v, hu', hv']
  have hsub : {y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z} ×ˢ
      {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r} ⊆
      Function.support (fun p : Mt k r × Mt k r => bet (Gm p x)) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hg : (Matrix.of (Gm (a, b) x) : Mat k r) ∈ GV k r :=
      hmul _ (hmul _ hb.1 _ ha.1) _ hx
    have h1 := hGL k r _ hg
    rw [Function.mem_support]
    show gN (Matrix.of (Gm (a, b) x) : Mat k r) ^ (-AB k r) ≠ 0
    exact (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hA : D.μW {y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z} ≠ 0 := by
    intro h0
    have hc : D.μW {y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z}ᶜ = 0 := D.haarW.conc
    apply D.haarW.ne_zero
    rw [← Measure.measure_univ_eq_zero]
    refine le_antisymm ?_ (zero_le')
    calc D.μW Set.univ = D.μW ({y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z} ∪
          {y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z}ᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
      _ = 0 := by rw [h0, hc, add_zero]
  have hB : D.μN {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r} ≠ 0 := by
    intro h0
    have hc : D.μN {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r}ᶜ = 0 := D.haarN.conc
    apply D.haarN.ne_zero
    rw [← Measure.measure_univ_eq_zero]
    refine le_antisymm ?_ (zero_le')
    calc D.μN Set.univ = D.μN ({y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r} ∪
          {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r}ᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
      _ = 0 := by rw [h0, hc, add_zero]
  have hprod : (D.μW.prod D.μN) ({y : Mt k r | (Matrix.of y : Mat k r) ∈ UWset k r D.z} ×ˢ
      {y : Mt k r | (Matrix.of y : Mat k r) ∈ Nset k r}) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hA hB
  unfold orbN
  rw [integral_pos_iff_support_of_nonneg (fun p => bet_nonneg _) hint]
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 hprod) (measure_mono hsub)
end ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
