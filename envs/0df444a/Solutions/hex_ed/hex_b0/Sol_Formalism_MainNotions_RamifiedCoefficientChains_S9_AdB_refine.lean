-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:50:03.938146+00:00
-- url     : https://prove2.me/submissions/41fef223-c82e-4020-a2b3-8d42b7fdc1f6

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_16.hex_de.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_canon
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_bc.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_adapted
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module O M]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
theorem _root_.solution (b : Basis ι O M) (S : Set ι) (P : Submodule O M) (hP : P ≤ span O (b '' S))
    (hsat : Formalism.MainNotions.UnusedSlot80.UnivF.Sat P) :
    ∃ b' : Basis ι O M, (∀ i ∉ S, b' i = b i) ∧ span O (b' '' S) = span O (b '' S) ∧
      P = span O (b' '' {i | b' i ∈ P}) := by
  set Q := span O (b '' S) with hQdef
  have hli : LinearIndependent O (fun i : S => b i) :=
    b.linearIndependent.comp (fun i : S => (i : ι)) Subtype.val_injective
  have hQ : span O (Set.range fun i : S => b i) = Q := by rw [hQdef, Set.image_eq_range]
  let bQ : Basis S O Q := (Basis.span hli).map (LinearEquiv.ofEq _ _ hQ)
  let P' : Submodule O Q := P.comap Q.subtype
  have hP' : Formalism.MainNotions.UnusedSlot80.UnivF.Sat P' := by
    intro a x ha hx
    exact hsat a x ha (by simpa [P'] using hx)
  obtain ⟨c, S'', hS''⟩ := Formalism.MainNotions.UnusedSlot80.UnivF.adapted bQ P' hP'
  let f : ι → M := fun i => if h : i ∈ S then ((c ⟨i, h⟩ : Q) : M) else b i
  have hcQ : ∀ y ∈ Q, ∀ i ∉ S, b.repr y i = 0 := by
    intro y hy i hi
    rw [hQdef, Basis.mem_span_image] at hy
    by_contra h
    exact hi (hy (Finsupp.mem_support_iff.2 h))
  have hfQ : ∀ i ∈ S, f i ∈ Q := fun i hi => by simp only [f, dif_pos hi]; exact (c _).2
  have hli' : LinearIndependent O f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hout : ∀ i ∉ S, g i = 0 := by
      intro i₀ hi₀
      have h1 := congrArg (fun y => b.repr y i₀) hg
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      rw [Finset.sum_eq_single i₀] at h1
      · simpa [f, dif_neg hi₀, Basis.repr_self] using h1
      · intro i _ hii
        by_cases hiS : i ∈ S
        · rw [hcQ _ (hfQ i hiS) i₀ hi₀, smul_zero]
        · simp [f, dif_neg hiS, Basis.repr_self, hii]
      · simp
    have e : ∑ i, g i • f i = ∑ j : S, g j • ((c j : Q) : M) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S),
        Finset.sum_eq_zero (s := Finset.univ.filter (fun i => ¬ i ∈ S))
          (fun i hi => by rw [hout i (Finset.mem_filter.1 hi).2, zero_smul]), add_zero,
        Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ S)) (p := fun i => i ∈ S) (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, dif_pos j.2]
    have hin : ∑ j : S, g j • c j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul]
      rw [← e, hg]
    have hc := Fintype.linearIndependent_iff.1 c.linearIndependent _ hin
    intro i
    by_cases hiS : i ∈ S
    · exact hc ⟨i, hiS⟩
    · exact hout i hiS
  have hsp : ⊤ ≤ span O (Set.range f) := by
    rw [← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hiS : i ∈ S
    · have hbQ : b i ∈ Q := subset_span ⟨i, hiS, rfl⟩
      have h1 : (⟨b i, hbQ⟩ : Q) ∈ span O (Set.range c) := by rw [c.span_eq]; trivial
      have h2 := Submodule.mem_map_of_mem (f := Q.subtype) h1
      rw [Submodule.map_span] at h2
      refine span_mono ?_ h2
      rintro _ ⟨y, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.1, by simp [f, dif_pos j.2]⟩
    · exact subset_span ⟨i, by simp [f, dif_neg hiS]⟩
  let b' := Basis.mk hli' hsp
  have hb' : ∀ i, b' i = f i := Basis.mk_apply hli' hsp
  have hP2 : P = span O (b' '' (Subtype.val '' (S'' : Set S))) := by
    have hPQ : P = map Q.subtype P' := by
      show P = map Q.subtype (comap Q.subtype P)
      rw [Submodule.map_comap_subtype, inf_eq_right.2 hP]
    rw [hPQ, hS'', Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j.1, ⟨j, hj, rfl⟩, by rw [hb']; simp [f, dif_pos j.2]⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨c j, ⟨j, hj, rfl⟩, by rw [hb']; simp [f, dif_pos j.2]⟩
  refine ⟨b', fun i hi => by rw [hb']; simp [f, dif_neg hi], ?_, canon b' P _ hP2⟩
  have himg : b' '' S = Q.subtype '' Set.range c := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨c ⟨i, hi⟩, ⟨_, rfl⟩, by rw [hb']; simp [f, dif_pos hi]⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.1, j.2, by rw [hb']; simp [f, dif_pos j.2]⟩
  rw [himg, ← Submodule.map_span, c.span_eq, Submodule.map_subtype_top]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
