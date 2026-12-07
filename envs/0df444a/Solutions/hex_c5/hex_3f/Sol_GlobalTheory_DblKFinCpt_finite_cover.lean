-- Prove2me | solution 1 for GlobalTheory.DblKFinCpt.finite_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:27.599485+00:00
-- url     : https://prove2.me/submissions/eb094571-d9c5-41f9-848c-fd3046370016

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
import Definitions.hex_7e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairStabiliserIntegral
import Theorems.hex_ad.hex_29.Thm_GlobalTheory_DblKFinCpt_map_piInf_eq_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_fc.hex_35.Thm_GlobalTheory_DblUnfoldCont_isCartan_dbl
import Theorems.hex_f8.hex_d1.Thm_GlobalTheory_DblUnfoldCont_isCompact_of_isStab_skew
import Theorems.hex_7e.hex_86.Thm_GlobalTheory_DblUnfoldCont_smul_blkMat
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblKFinCpt
namespace GlobalTheory.DblKFinCpt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W) (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ →
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    ∀ K₂ : Subgroup (UA σ W₂.J), IsStab B K₂ → ∀ N ∈ 𝓝 (1 : UA σ W₂.J),
      ∃ s : Finset (UA σ W₂.J), (∀ k ∈ s, k ∈ K₂ ∧ k ∈ UAt σ W₂ (sndA F)) ∧
        ∀ f ∈ K₂, f ∈ UAt σ W₂ (sndA F) → ∃ k ∈ s, k⁻¹ * f ∈ N ∧ k⁻¹ * f ∈ UAt σ W₂ (sndA F) := by
  intro F E _ _ _ _ _ σ B n d Xs W M χX χW om r s' r₁ s₁ hP W₂ hJ hL K₂ hK N hN
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI := (GlobalTheory.UnipCT.topFacts σ W₂.J).1
  let W₃ : Spc F E (d + d) := ⟨W₂.J, W₂.L, fun w => blkMat finSumFinEquiv (W.θ w) (-W.θ w), W₂.bas⟩
  have hL₃ : W₃.L.IsLattice E := by
    show W₂.L.IsLattice E
    rw [hL]; haveI : Submodule.IsLattice E W.L := hP.skew.lat; infer_instance
  have hθ₃ : ∀ w, IsCartan (Complex.I • W₃.J.map (B.emb w).1) (W₃.θ w) := by
    intro w
    show IsCartan (Complex.I • W₂.J.map (B.emb w).1) (blkMat finSumFinEquiv (W.θ w) (-W.θ w))
    rw [hJ, dblGram, blkMat_map _ _ (map_zero _), Matrix.map_neg _ (map_neg _), GlobalTheory.DblUnfoldCont.smul_blkMat, smul_neg]
    exact GlobalTheory.DblUnfoldCont.isCartan_dbl _ _ (hP.skew.cartan w)
  have hKc : IsCompact ((GlobalTheory.StabHaar.stabK B W₃ : Subgroup (UA σ W₃.J)) : Set (UA σ W₃.J)) :=
    GlobalTheory.DblUnfoldCont.isCompact_of_isStab_skew hP.base.cm B W₃ hL₃ hθ₃ (GlobalTheory.StabHaar.isStab_stabK B W₃)
  have hC : IsCompact ((KAt (GlobalTheory.StabHaar.stabK B W₃) (sndA F) : Subgroup (UA σ W₃.J)) : Set (UA σ W₃.J)) :=
    isCompact_KAt hKc (sndA F)
  have hCeq : ∀ f : UA σ W₂.J, (f ∈ K₂ ∧ f ∈ UAt σ W₂ (sndA F)) ↔
      f ∈ ((KAt (GlobalTheory.StabHaar.stabK B W₃) (sndA F) : Subgroup (UA σ W₃.J)) : Set (UA σ W₃.J)) := by
    intro f
    have h1 : ∀ w, (mat f).map (piInf (B.emb w)) = 1 → ∀ θ : Matrix (Fin (d + d)) (Fin (d + d)) ℂ,
        Commute ((mat f).map (piInf (B.emb w))) θ := fun w hw θ => by rw [hw]; exact Commute.one_left _
    constructor
    · rintro ⟨hf1, hf2⟩
      refine ⟨⟨fun w => h1 w (map_piInf_eq_one W₂ f hf2 (B.emb w)) _, ((hK f).1 hf1).2⟩, hf2⟩
    · rintro ⟨⟨_, hf1⟩, hf2⟩
      exact ⟨(hK f).2 ⟨fun w => h1 w (map_piInf_eq_one W₂ f hf2 (B.emb w)) _, hf1⟩, hf2⟩
  obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover (fun k : UA σ W₂.J => (fun f => k⁻¹ * f) ⁻¹' N) (fun k _ => by
    refine (continuous_mul_left k⁻¹).continuousAt.preimage_mem_nhds ?_
    rw [inv_mul_cancel]; exact hN)
  refine ⟨t, fun k hk => (hCeq k).2 (ht k hk), fun f hf1 hf2 => ?_⟩
  obtain ⟨k, hk, hfk⟩ := Set.mem_iUnion₂.1 (hcov ((hCeq f).1 ⟨hf1, hf2⟩))
  exact ⟨k, hk, hfk, (UAtSub σ W₂ (sndA F)).mul_mem ((UAtSub σ W₂ (sndA F)).inv_mem ((hCeq k).2 (ht k hk)).2) hf2⟩
end GlobalTheory.DblKFinCpt
