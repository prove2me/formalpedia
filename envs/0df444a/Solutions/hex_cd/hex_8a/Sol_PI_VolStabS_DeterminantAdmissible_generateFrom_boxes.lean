-- Prove2me | solution 1 for PI.VolStabS.DeterminantAdmissible.generateFrom_boxes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:33:24.158151+00:00
-- url     : https://prove2.me/submissions/48fd718a-0617-4649-a4d3-c9e9b2125786

import Mathlib
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_91.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmB
import Theorems.hex_18.hex_c0.Thm_PI_VolStabS_DeterminantAdmissible_isOpen_boxS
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


section
noncomputable section
namespace PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
section Boxes
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
private theorem preimage_sub_integers_mem_and_eq_of_mem (v : HeightOneSpectrum (𝓞 F)) (a : Fv F v) :
    IsClopen ((fun z => z - a) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v))) ∧
      IsCompact ((fun z => z - a) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v))) ∧
      a ∈ (fun z => z - a) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v)) ∧
      (a ∈ v.adicCompletionIntegers F →
        (fun z => z - a) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v)) =
          (v.adicCompletionIntegers F : Set (Fv F v))) := by
  have hOc := AdicCompletionValuation.isCompact_adicCompletionIntegers F v
  have hOo : IsOpen (v.adicCompletionIntegers F : Set (Fv F v)) := Valued.isOpen_valuationSubring _
  refine ⟨IsClopen.preimage ⟨hOc.isClosed, hOo⟩ (continuous_id.sub continuous_const),
    (Homeomorph.subRight a).isCompact_preimage.2 hOc, ?_, fun ha => ?_⟩
  · simp only [mem_preimage, sub_self, SetLike.mem_coe]
    exact zero_mem _
  · ext z
    simp only [mem_preimage, SetLike.mem_coe]
    constructor
    · intro h
      simpa using add_mem h ha
    · intro h
      exact sub_mem h ha
private theorem exists_restricted_box_subset_of_isOpen {x : Af F} {U : Set (Af F)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ E : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v),
      (∀ v, IsClopen (E v) ∧ IsCompact (E v)) ∧
      (∀ᶠ v in cofinite, E v = (v.adicCompletionIntegers F : Set (Fv F v))) ∧
      (∀ v, x v ∈ E v) ∧ {z : Af F | ∀ v, z v ∈ E v} ⊆ U := by
  classical
  have hA : ∀ v : HeightOneSpectrum (𝓞 F),
      IsOpen (v.adicCompletionIntegers F : Set (Fv F v)) :=
    fun v => Valued.isOpen_valuationSubring _
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | x v ∈ v.adicCompletionIntegers F} with hSdef
  have hSc : S ∈ cofinite := x.2
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.2 hSc
  let x' : Πʳ v : HeightOneSpectrum (𝓞 F),
      [Fv F v, (v.adicCompletionIntegers F : Set (Fv F v))]_[𝓟 S] :=
    ⟨fun v => x v, eventually_principal.2 fun v hv => hv⟩
  have hUx : U ∈ 𝓝 (RestrictedProduct.inclusion _ _ hS x') := hU.mem_nhds hx
  rw [RestrictedProduct.nhds_eq_map_inclusion hA hS] at hUx
  have hUx2 : (RestrictedProduct.inclusion _ _ hS) ⁻¹' U ∈ 𝓝 x' := hUx
  rw [RestrictedProduct.isEmbedding_coe_of_principal.nhds_eq_comap, mem_comap] at hUx2
  obtain ⟨N, hN, hNU⟩ := hUx2
  rw [nhds_pi, Filter.mem_pi] at hN
  obtain ⟨I, hI, t, ht, hIt⟩ := hN
  have key : ∀ v, ∃ V : Set (Fv F v), IsClopen V ∧ x v ∈ V ∧
      V ⊆ t v ∩ (fun z => z - x v) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v)) := by
    intro v
    obtain ⟨hT1, -, hT3, -⟩ := preimage_sub_integers_mem_and_eq_of_mem v (x v)
    obtain ⟨W, hWt, hWo, hxW⟩ := mem_nhds_iff.1 (ht v)
    obtain ⟨V, hV, hxV, hVW⟩ :=
      (loc_compact_Haus_tot_disc_of_zero_dim (H := Fv F v)).exists_subset_of_mem_open
        (show x v ∈ W ∩ _ from ⟨hxW, hT3⟩) (hWo.inter hT1.isOpen)
    exact ⟨V, hV, hxV, hVW.trans (inter_subset_inter_left _ hWt)⟩
  choose V hVc hxV hVsub using key
  obtain ⟨E, hEv⟩ : ∃ E : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v), ∀ v, E v =
      if v ∈ I then V v
      else (fun z => z - x v) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v)) :=
    ⟨_, fun v => rfl⟩
  have hEsub : ∀ v, E v ⊆ (fun z => z - x v) ⁻¹' (v.adicCompletionIntegers F : Set (Fv F v)) := by
    intro v
    by_cases hv : v ∈ I
    · rw [hEv v, if_pos hv]
      exact (hVsub v).trans inter_subset_right
    · rw [hEv v, if_neg hv]
  refine ⟨E, fun v => ?_, ?_, fun v => ?_, ?_⟩
  · obtain ⟨hT1, hT2, -, -⟩ := preimage_sub_integers_mem_and_eq_of_mem v (x v)
    by_cases hv : v ∈ I
    · rw [hEv v, if_pos hv]
      exact ⟨hVc v, hT2.of_isClosed_subset (hVc v).1 ((hVsub v).trans inter_subset_right)⟩
    · rw [hEv v, if_neg hv]
      exact ⟨hT1, hT2⟩
  · filter_upwards [hSc, hI.compl_mem_cofinite] with v hvS hvI
    rw [hEv v, if_neg hvI]
    exact (preimage_sub_integers_mem_and_eq_of_mem v (x v)).2.2.2 hvS
  · by_cases hv : v ∈ I
    · rw [hEv v, if_pos hv]
      exact hxV v
    · rw [hEv v, if_neg hv]
      exact (preimage_sub_integers_mem_and_eq_of_mem v (x v)).2.2.1
  · intro z hz
    have hz1 : ∀ v, z v ∈ E v := hz
    have hzE : ∀ v, z v - x v ∈ v.adicCompletionIntegers F := fun v => hEsub v (hz1 v)
    let z' : Πʳ v : HeightOneSpectrum (𝓞 F),
        [Fv F v, (v.adicCompletionIntegers F : Set (Fv F v))]_[𝓟 S] :=
      ⟨fun v => z v, eventually_principal.2 fun v hv => by
        have h2 : x v ∈ v.adicCompletionIntegers F := hv
        simpa using add_mem (hzE v) h2⟩
    have hz' : z' ∈ ((↑) : _ → Π v, Fv F v) ⁻¹' N := hIt fun v hv => by
      have h := hz1 v
      rw [hEv v, if_pos hv] at h
      exact ((hVsub v) h).1
    exact hNU hz'
end Boxes
end PI.VolStabS.DeterminantAdmissible
end
end

set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
namespace PI.VolStabS.DeterminantAdmissible
theorem _root_.solution : generateFrom (boxes F ι) = (MeasurableSpace.pi : MeasurableSpace (ι → Af F)) := by
  refine le_antisymm (generateFrom_le ?_) ?_
  · rintro s ⟨D, hD, rfl⟩
    exact (isOpen_boxS hD).measurableSet
  · have hb : (MeasurableSpace.pi : MeasurableSpace (ι → Af F)) = borel (ι → Af F) :=
      BorelSpace.measurable_eq
    rw [hb, borel]
    refine generateFrom_le fun O hO => ?_
    have hO' : IsOpen O := hO
    set Bs : Set (Set (ι → Af F)) := {s | s ∈ boxes F ι ∧ s ⊆ O} with hBs
    obtain ⟨T, hTc, hTB, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable Bs (fun s hs => by
      obtain ⟨D, hD, hsD⟩ := hs.1
      rw [hsD]
      exact isOpen_boxS hD)
    have hOU : ⋃₀ Bs = O := by
      refine Subset.antisymm (sUnion_subset fun s hs => hs.2) fun y hy => ?_
      have hN : O ∈ 𝓝 y := hO'.mem_nhds hy
      rw [nhds_pi, Filter.mem_pi] at hN
      obtain ⟨I, -, t, ht, hIt⟩ := hN
      have hE : ∀ c, ∃ E : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v),
          (∀ v, IsClopen (E v) ∧ IsCompact (E v)) ∧
          (∀ᶠ v in cofinite, E v = (v.adicCompletionIntegers F : Set (Fv F v))) ∧
          (∀ v, y c v ∈ E v) ∧ {z : Af F | ∀ v, z v ∈ E v} ⊆ t c := fun c => by
        obtain ⟨U, hUt, hUo, hyU⟩ := mem_nhds_iff.1 (ht c)
        obtain ⟨E, h1, h2, h3, h4⟩ := exists_restricted_box_subset_of_isOpen hUo hyU
        exact ⟨E, h1, h2, h3, h4.trans hUt⟩
      choose E hE1 hE2 hE3 hE4 using hE
      have hyE : y ∈ boxS E := by
        show ∀ c v, y c v ∈ E c v
        exact fun c v => hE3 c v
      refine ⟨boxS E, ⟨⟨E, ⟨hE1, eventually_all.2 hE2⟩, rfl⟩, fun z hz => hIt fun c _ => ?_⟩, hyE⟩
      have hz' : ∀ c v, z c v ∈ E c v := hz
      exact hE4 c (hz' c)
    rw [← hOU, ← hTU]
    exact MeasurableSet.sUnion hTc fun s hs => measurableSet_generateFrom (hTB hs).1
end PI.VolStabS.DeterminantAdmissible
