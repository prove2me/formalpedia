-- Prove2me | solution 1 for GlobalTheory.RankTwoCount.defClassNum_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:52:08.059455+00:00
-- url     : https://prove2.me/submissions/79a45862-bb72-4d4f-9f86-b5c7e32e50c5

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberLeMinkowskiCount
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVectorStatement
import Definitions.hex_25.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLeStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLeStatement
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankTStatement
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRankOneHermitianLatticeClassesLeStatement
import Definitions.hex_00.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBound
import Theorems.hex_52.hex_eb.Thm_GlobalTheory_RankTwoCount_enat_card_le_of_rel
import Theorems.hex_e3.hex_02.Thm_GlobalTheory_RankTwoCount_lineRel_out
import Theorems.hex_24.hex_2a.Thm_GlobalTheory_RankTwoCount_mem_pull
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_RankTwoCount_pull_isLattice
import Theorems.hex_12.hex_20.Thm_GlobalTheory_RankTwoCount_pull_unimodular
import Theorems.hex_9d.hex_50.Thm_GlobalTheory_RankTwoCount_pull_pos
import Theorems.hex_70.hex_b1.Thm_GlobalTheory_RankTwoCount_diag_conj
import Theorems.hex_ae.hex_18.Thm_GlobalTheory_RankTwoCount_diag_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_94.Thm_GlobalTheory_T_definiteUnimodularPlane_split_along_vector
import Theorems.hex_84.hex_7e.Thm_GlobalTheory_T_exists_short_vector_unimodular_hermitian_lattice_rank_two
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RankTwoCount
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.RankTwoCount
theorem _root_.solution (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) :
    defClassNum E 2 ≤ ENat.card (GlueData E ((2 * Formalism.HermitianLatticesTheory.vInv E) ^ Formalism.HermitianLatticesTheory.fDeg E)) := by
  unfold defClassNum
  refine enat_card_le_of_rel (fun c t => ∃ X, Quot.mk _ X = c ∧
    X.1 = (Matrix.diagonal ![(Quot.out t.2.1).1.1, (Quot.out t.2.2.1).1.1], t.2.2.2.1)) ?_ ?_
  · intro c
    obtain ⟨⟨⟨J, Λ⟩, hJ, hpos, hlat, huni⟩, rfl⟩ := Quot.exists_rep c
    obtain ⟨u, hu, hu0, hub⟩ := GlobalTheory.T.exists_short_vector_unimodular_hermitian_lattice_rank_two E hE J hJ hpos Λ hlat huni
    obtain ⟨γ, β₁, β₂, N₁, N₂, 𝔫, hγ, s₁, s₂, hp, l₁, l₂, m₁, m₂, e₁, e₂, n0, nr, nb⟩ :=
      GlobalTheory.T.definiteUnimodularPlane_split_along_vector E hE J hJ hpos Λ hlat huni u hu hu0 _ hub
    have h𝔫 : 𝔫 ∈ realIdeals E ((2 * Formalism.HermitianLatticesTheory.vInv E) ^ Formalism.HermitianLatticesTheory.fDeg E) :=
      ⟨n0, nr, by rwa [← pow_mul, mul_comm _ 2]⟩
    let Y₁ : Lines (Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫) := ⟨(β₁, N₁), s₁, fun φ => (hp φ).1, l₁, e₁⟩
    let Y₂ : Lines (Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫) := ⟨(β₂, N₂), s₂, fun φ => (hp φ).2, l₂, e₂⟩
    obtain ⟨c₁, hc₁, k₁, j₁⟩ := lineRel_out Y₁
    obtain ⟨c₂, hc₂, k₂, j₂⟩ := lineRel_out Y₂
    set q₁ : LineCls (Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫) := Quot.mk _ Y₁ with hq₁
    set q₂ : LineCls (Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫) := Quot.mk _ Y₂ with hq₂
    let δ : GL (Fin 2) E := γ * diagGL c₁ c₂ hc₁ hc₂
    have hδv : (δ : Matrix (Fin 2) (Fin 2) E) = γ * Matrix.diagonal ![c₁, c₂] := rfl
    have hδ : (δ : Matrix (Fin 2) (Fin 2) E)ᴴ * J * (δ : Matrix (Fin 2) (Fin 2) E) =
        Matrix.diagonal ![(Quot.out q₁).1.1, (Quot.out q₂).1.1] := by
      rw [← k₁, ← k₂, ← diag_conj, ← hγ, hδv, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hu' := pull_unimodular δ J Λ huni
    have hp' := pull_pos δ J hpos
    have hh : ((δ : Matrix (Fin 2) (Fin 2) E)ᴴ * J * (δ : Matrix (Fin 2) (Fin 2) E))ᴴ =
        (δ : Matrix (Fin 2) (Fin 2) E)ᴴ * J * (δ : Matrix (Fin 2) (Fin 2) E) := by
      have hJ' : Jᴴ = J := hJ
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hJ', Matrix.mul_assoc]
    rw [hδ] at hu' hp' hh
    have hl' := pull_isLattice δ Λ hlat
    refine ⟨⟨⟨𝔫, h𝔫⟩, q₁, q₂, pull δ Λ, hl', hu', fun t => ?_, fun t => ?_⟩,
      ⟨(_, pull δ Λ), hh, hp', hl', hu'⟩, Quot.sound ⟨δ, hδ, fun y => Iff.rfl⟩, rfl⟩
    · rw [mem_pull, hδv, ← mulVec_mulVec, diag_mulVec, mul_zero, ← m₁]
      exact (j₁ t).symm
    · rw [mem_pull, hδv, ← mulVec_mulVec, diag_mulVec, mul_zero, ← m₂]
      exact (j₂ t).symm
  · rintro _ _ t ⟨X, rfl, hX⟩ ⟨X', rfl, hX'⟩
    rw [Subtype.ext (hX.trans hX'.symm)]
end GlobalTheory.RankTwoCount
