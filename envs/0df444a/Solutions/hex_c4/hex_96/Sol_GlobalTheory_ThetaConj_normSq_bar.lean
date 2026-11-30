-- Prove2me | solution 1 for GlobalTheory.ThetaConj.normSq_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:37:34.55949+00:00
-- url     : https://prove2.me/submissions/d37938df-ce4f-4b12-ab4f-359637136422

import Theorems.hex_fe.hex_54.Thm_GlobalTheory_exists_isFundamentalDomain_subgroup
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValues
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatible
import Theorems.hex_86.hex_fc.Thm_GlobalTheory_ThetaConj_area_lamBar
import Theorems.hex_47.hex_db.Thm_GlobalTheory_ThetaConj_qH_bar
import Theorems.hex_7b.hex_e4.Thm_GlobalTheory_ThetaConj_vBar_mem_La
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_ThetaConj_dens_U
import Theorems.hex_f0.hex_c8.Thm_GlobalTheory_ThetaConj_dens_add
import Theorems.hex_4d.hex_e0.Thm_GlobalTheory_ThetaConj_dens_bar
import Theorems.hex_0f.hex_12.Thm_GlobalTheory_ThetaConj_discrete_of_qH_int
import Theorems.hex_64.hex_9e.Thm_GlobalTheory_ThetaConj_average_bar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaConj
open MeasureTheory
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaConj
theorem _root_.solution {T : Tor D} (hT : 0 < area T.abelian₂)
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hA : ∀ x ∈ La D T L L', ∃ m : ℤ, qH D T x = m) {G : VC D N N' → ℂ} (hG : G ∈ Th D T L L')
    (x : VC D N N') :
    normSq D (torBar D T) (La D (torBar D T) L L') (cBar D (U D T x G)) =
      normSq D T (La D T L L') (U D T x G) := by
  have d1 := discrete_of_qH_int hT hA
  have d2 : DiscreteTopology (La D (torBar D T) L L') := by
    refine discrete_of_qH_int (T := torBar D T) ((area_lamBar T.abelian₂).symm ▸ hT) fun y hy => ?_
    obtain ⟨y, rfl⟩ : ∃ y', y = vBar D y' := ⟨_, (vBar_vBar y).symm⟩
    rw [qH_bar]
    exact hA y (vBar_mem_La.1 hy)
  have checkedAdditiveDomain {H : Type} [AddGroup H] [TopologicalSpace H]
      [IsTopologicalAddGroup H] [SecondCountableTopology H] (Γ : AddSubgroup H)
      [DiscreteTopology Γ] [MeasurableSpace H] [BorelSpace H] :
      ∃ D : Set H, MeasurableSet D ∧ (∀ (x : H), ∃! g : Γ, g +ᵥ x ∈ D) ∧
        ∀ μ : Measure H, IsAddFundamentalDomain Γ D μ := by
    let Δ : Subgroup (Multiplicative H) := Γ.toSubgroup
    letI : SecondCountableTopology (Multiplicative H) := ‹SecondCountableTopology H›
    letI : MeasurableSpace (Multiplicative H) := ‹MeasurableSpace H›
    letI : BorelSpace (Multiplicative H) := ‹BorelSpace H›
    letI : DiscreteTopology Δ := ‹DiscreteTopology Γ›
    obtain ⟨D, hD, h, hF⟩ := _root_.GlobalTheory.exists_isFundamentalDomain_subgroup (G := Multiplicative H) Δ
    refine ⟨D, hD, h, ?_⟩
    intro μ
    have hμ := hF μ
    exact ⟨hμ.nullMeasurableSet, hμ.ae_covers, hμ.aedisjoint⟩
  have c2 : Countable (La D (torBar D T) L L') := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨P, -, -, hP⟩ := checkedAdditiveDomain (La D T L L')
  obtain ⟨Q, -, -, hQ⟩ := checkedAdditiveDomain (La D (torBar D T) L L')
  have hP' := Classical.epsilon_spec
    (p := fun Fd => IsAddFundamentalDomain (La D T L L') Fd volume) ⟨P, hP volume⟩
  have hQ' := Classical.epsilon_spec
    (p := fun Fd => IsAddFundamentalDomain (La D (torBar D T) L L') Fd volume) ⟨Q, hQ volume⟩
  have := average_bar (fun _ => vBar_mem_La) (f := dens T (U D T x G)) (fun a ha z => by
    rw [dens_U, dens_U, add_comm a z, add_right_comm, dens_add hG ha]) hP' hQ'
  simp only [← dens_bar] at this
  exact this
end GlobalTheory.ThetaConj
