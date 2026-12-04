-- Prove2me | solution 1 for GlobalTheory.DegAsm.PerDat.one_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:22:27.795769+00:00
-- url     : https://prove2.me/submissions/285b2159-8197-4572-8433-8b905576aec1

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_d0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfMulMem
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairScalarEqQuotIdealsNormLeStatement
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_65.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometryStatement
import Definitions.hex_5b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormUniqueUpToUnipotentStatement
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedBlockAntidiagWithLeadingMinorsEncardLeStatement
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_71.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumWeightsInequivalentHermFrameTermsLeStatement
import Definitions.hex_70.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumInvariantUnderUnipotentStatement
import Definitions.hex_c5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFrameVectorMemCommonSubspace
import Theorems.hex_11.hex_aa.Thm_GlobalTheory_DegAsm_PerDat_Carr_trans
import Theorems.hex_02.hex_be.Thm_GlobalTheory_DegAsm_PerDat_carr_of_sameGr
import Theorems.hex_6f.hex_14.Thm_GlobalTheory_DegAsm_PerDat_carr_of_eq
import Theorems.hex_f0.hex_81.Thm_GlobalTheory_DegAsm_PerDat_carr_inv_of_eq
import Theorems.hex_a7.hex_be.Thm_GlobalTheory_DegAsm_PerDat_carr_of_inN
import Theorems.hex_47.hex_d6.Thm_GlobalTheory_DegAsm_PerDat_finrank_wt
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3f.hex_69.Thm_GlobalTheory_DegAsm_AdaptInv_flagFramesSameGraded_definitePartLattice_eq
import Theorems.hex_74.hex_c3.Thm_GlobalTheory_DegAsm_AdaptInv_inN_of
import Theorems.hex_d5.hex_d4.Thm_GlobalTheory_DegAsm_AdaptInv_iotaGraph_eq
import Theorems.hex_e8.hex_b8.Thm_GlobalTheory_DegAsm_AdaptInv_latL_eq
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_DegAsm_AdaptInv_sameGr_symm
import Theorems.hex_f5.hex_2d.Thm_GlobalTheory_DegAsm_FixedForm_main
import Theorems.hex_06.hex_cf.Thm_GlobalTheory_DegAsm_NFUnique_Cmp_symm
import Theorems.hex_1b.hex_a0.Thm_GlobalTheory_DegAsm_NFUnique_main
import Theorems.hex_4e.hex_be.Thm_GlobalTheory_DegAsm_WeightInf_main
import Theorems.hex_38.hex_32.Thm_GlobalTheory_DegAsm_adapt_invariants
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_76.hex_ca.Thm_GlobalTheory_DegCnt_FixIdx_main
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_23.hex_65.Thm_GlobalTheory_DegCnt_GlueZ_main
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_DegCnt_InnerIndex_main
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_DegCnt_NearCount_main
import Theorems.hex_82.hex_4a.Thm_GlobalTheory_DegCnt_NormOneCount_main
import Theorems.hex_f3.hex_6b.Thm_GlobalTheory_DegCnt_OmCount_main
import Theorems.hex_c4.hex_32.Thm_GlobalTheory_DegCnt_PosJ_inN_of
import Theorems.hex_87.hex_77.Thm_GlobalTheory_DegCnt_PosJ_main
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_DegCnt_PrimPerp_main
import Theorems.hex_8f.hex_8b.Thm_GlobalTheory_DegCnt_SplitIdx_main
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_DegCnt_SplitLift_main
import Theorems.hex_0f.hex_03.Thm_GlobalTheory_DegCnt_StabInv_iotaGraph_eq
import Theorems.hex_d0.hex_af.Thm_GlobalTheory_DegCnt_StabInv_latL_eq
import Theorems.hex_26.hex_74.Thm_GlobalTheory_DegCnt_StabInv_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_HermLat_mem_isomGrp
import Theorems.hex_0d.hex_33.Thm_GlobalTheory_IntMulIntegral_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_OrbitDenom_main
import Theorems.hex_03.hex_69.Thm_GlobalTheory_T_embeddedDatum_invariant_under_unipotent
import Theorems.hex_a5.hex_88.Thm_GlobalTheory_T_exists_hermFramePairNormalForm_moved_by_isometry
import Theorems.hex_c9.hex_4c.Thm_GlobalTheory_T_hermFramePairNormalForm_unique_up_to_unipotent
import Theorems.hex_1f.hex_53.Thm_GlobalTheory_T_sum_weights_inequivalent_hermFrameTerms_le
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_UnipStab_inN_inv
import Theorems.hex_46.hex_f3.Thm_GlobalTheory_UnipStab_inN_mul
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.PerDat
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W] {H : HermSpace K V} {HW : HermSpace K W} {e : W →ₗ[K] V} {r : ℕ}
namespace GlobalTheory.DegAsm.PerDat
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) {F : FlagD H r} {𝔡 : Ideal (𝓞 K)} {g : ℕ} {Λ : Submodule (𝓞 K) V}
    {ι : Type} (s : Finset ι) (G : ι → FlagD H r) (N : ι → NF H r) (G₀ : FlagD H r) (N₀ : NF H r) (hg : 1 ≤ g)
    (he : IsEmb F HW e) (h₀ : Adapt F G₀ 𝔡 N₀) (ht₀ : N₀.IsTerm g Λ)
    (hN : ∀ i ∈ s, Adapt F (G i) 𝔡 (N i) ∧ (N i).IsTerm g Λ ∧ N₀.j = (N i).j ∧ N₀.c = (N i).c ∧ N₀.T = (N i).T ∧
      pairM N₀.F N₀.F' N₀.j = pairM (N i).F (N i).F' (N i).j ∧ datOf F (G i) e g Λ = datOf F G₀ e g Λ)
    (hinj : ∀ i ∈ s, ∀ i' ∈ s, FrEqv F Λ (G i) (G i') → i = i') :
    ∑ i ∈ s, omI F (G i) 𝔡 Λ ≤ N₀.NT ^ 2 * ((N₀.Del / N₀.gI g Λ) ^ ((Module.finrank K W : ℝ) / 2) *
      N₀.Del ^ (cf K + 2) * (N₀.Db * N₀.Del * N₀.NT) ^ (10000 * (r + 1) ^ 3)) := by
  have hex : ∀ i ∈ s, ∃ σ : V ≃ₗ[K] V, F.InN (σ : V →ₗ[K] V) ∧
      ∀ a, σ (N₀.F.e a) = (N i).F.e a ∧ σ (N₀.F'.e a) = (N i).F'.e a := fun i hi => by
    obtain ⟨a1, -, a2, a3, a4, a5, -⟩ := hN i hi
    exact GlobalTheory.T.hermFramePairNormalForm_unique_up_to_unipotent K V H hK r F N₀ (N i) h₀.2.1 a1.2.1 a2 a3 a4 a5
  choose! σ hσ hσe using hex
  have hcan : ∀ i, σ i • ((σ i)⁻¹ • Λ) = Λ := fun i => smul_inv_smul _ _
  have hmove : ∀ i ∈ s, omI F (G i) 𝔡 Λ ≤ N₀.om ((σ i)⁻¹ • Λ) ∧ N₀.IsTerm g ((σ i)⁻¹ • Λ) := fun i hi => by
    obtain ⟨a1, a2, -⟩ := hN i hi
    obtain ⟨N', b1, -, -, -, b2, -, b3⟩ := GlobalTheory.T.exists_hermFramePairNormalForm_moved_by_isometry K V H hK r N₀ (σ i) ((mem_isomGrp H _).2 (hσ i hi).1)
    obtain ⟨c1, c2, -⟩ := b3 g ((σ i)⁻¹ • Λ)
    rw [hcan] at c1 c2
    have hA : Adapt F (G i) 𝔡 N' := by
      refine ⟨b2.trans h₀.1, fun a => ?_, fun a => ?_⟩
      · rw [(b1 a).1, (hσe i hi a).1]; exact a1.2.1 a
      · rw [(b1 a).2, (hσe i hi a).2]; exact a1.2.2 a
    refine ⟨c1 ▸ ((WeightInf.main K V H hK r).2 F (G i) 𝔡 Λ).2.1 N' hA, c2.1 ?_⟩
    have haa : N'.aa = (N i).aa := by
      funext a; simp only [NF.aa, hA.1, a1.1]
    rw [((adapt_invariants K V H hK r F (G i) 𝔡 N' hA).2.2.2.2.2.2.2.2 g Λ).1, haa]
    exact ((adapt_invariants K V H hK r F (G i) 𝔡 (N i) a1).2.2.2.2.2.2.2.2 g Λ).1.1 a2
  refine (Finset.sum_le_sum fun i hi => (hmove i hi).1).trans ?_
  rw [← finrank_wt hK he h₀]
  refine GlobalTheory.T.sum_weights_inequivalent_hermFrameTerms_le K V H hK r N₀ g Λ ι s (fun i => (σ i)⁻¹ • Λ) hg ht₀ (fun i hi => ?_) ?_
  · obtain ⟨a1, -, -, -, -, -, a2⟩ := hN i hi
    have hc : Carr (1 * (σ i * 1)) G₀ (G i) :=
      ((carr_of_sameGr (AdaptInv.sameGr_symm h₀.2.2)).trans (carr_of_eq fun a => (hσe i hi a).2)).trans
        (carr_of_sameGr a1.2.2)
    rw [one_mul, mul_one] at hc
    obtain ⟨d1, d2⟩ := GlobalTheory.T.embeddedDatum_invariant_under_unipotent K V W H HW e hK r F G₀ (G i) 𝔡 N₀ g he h₀
    obtain ⟨e1, -, e2⟩ := d1 (σ i) ((σ i)⁻¹ • Λ) (hσ i hi) hc
    rw [hcan] at e1 e2
    obtain ⟨f1, f2⟩ := d2 ((σ i)⁻¹ • Λ) Λ (e1.symm.trans a2)
    refine ⟨(hmove i hi).2, ?_, ?_, ?_⟩
    · rw [AdaptInv.latL_eq h₀.2.1 h₀.2.2, AdaptInv.latL_eq h₀.2.1 h₀.2.2, e2]
    · rw [AdaptInv.flagFramesSameGraded_definitePartLattice_eq h₀.2.2 h₀.2.1, AdaptInv.flagFramesSameGraded_definitePartLattice_eq h₀.2.2 h₀.2.1, f1]
    · rw [AdaptInv.iotaGraph_eq h₀.2.1 h₀.2.2, AdaptInv.iotaGraph_eq h₀.2.1 h₀.2.2, f2]
  · rintro i hi i' hi' ⟨ρ, hρ, hρe⟩
    obtain ⟨r1, r2⟩ := (GlobalTheory.UnipStab.mem_R N₀ ρ).1 hρ
    refine hinj i hi i' hi' ⟨σ i' * (ρ * (σ i)⁻¹), GlobalTheory.UnipStab.inN_mul (hσ i' hi') (GlobalTheory.UnipStab.inN_mul
      (AdaptInv.inN_of (AdaptInv.sameGr_symm h₀.2.1) _ r1) (GlobalTheory.UnipStab.inN_inv (hσ i hi))), ?_, ?_⟩
    · rw [mul_smul, mul_smul]
      exact (congrArg (fun L => σ i' • L) hρe).trans (hcan i')
    · have hc : Carr (1 * (σ i' * (ρ * ((σ i)⁻¹ * 1)))) (G i) (G i') :=
        ((((carr_of_sameGr (AdaptInv.sameGr_symm (hN i hi).1.2.2)).trans
          (carr_inv_of_eq fun a => (hσe i hi a).2)).trans (carr_of_inN r2)).trans
          (carr_of_eq fun a => (hσe i' hi' a).2)).trans (carr_of_sameGr (hN i' hi').1.2.2)
      rw [one_mul, mul_one] at hc
      exact hc
end GlobalTheory.DegAsm.PerDat
