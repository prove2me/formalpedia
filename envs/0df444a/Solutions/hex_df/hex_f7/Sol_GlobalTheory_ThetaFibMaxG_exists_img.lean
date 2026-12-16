-- Prove2me | solution 1 for GlobalTheory.ThetaFibMaxG.exists_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:46.421858+00:00
-- url     : https://prove2.me/submissions/799c46a7-3ef7-415b-ab8d-bebaf9f671b0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivOpSpec
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaNonvanishing
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureMemPureSpanG
import Theorems.hex_2c.hex_1b.Thm_GlobalTheory_ThetaFibMaxG_smul_mk
import Theorems.hex_18.hex_4b.Thm_GlobalTheory_ThetaFibMaxG_ops_iota
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_91.Thm_GlobalTheory_ThetaFibMax_mem_quotSub
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_ThetaFibMax_ops_iota
import Theorems.hex_c7.hex_bc.Thm_GlobalTheory_ThetaFibMax_smul_mk
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibMaxG
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThetaFibMax
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
set_option synthInstance.maxHeartbeats 400000
variable (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (Gd : (∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) → Prop) (N : Submodule ℂ (Fn F n d))
  (hN : GlobalTheory.ThetaFac.WStable B om (DG B M Gd) N)
variable {B M om Gd N hN}
namespace GlobalTheory.ThetaFibMaxG
theorem _root_.solution
    (hstd : ∀ᶠ v in Filter.cofinite, M.vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (hGd : ∀ φ, Gd φ → Good M φ)
    (hP3 : ∀ γ ∈ Lines σ W, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₂ → f₂ = f₁)
    (hP4 : ∀ k ∈ KInf σ W B.emb, ∀ f ∈ M.Pol B.ψ B.emb, ∃ f₁ ∈ M.Pol B.ψ B.emb,
      Acts (evI F) (om (1, k)) f f₁ ∧ ∀ f₂ : SInf F (Fin n × Fin d), Acts (evI F) (om (1, k)) f f₂ → f₂ = f₁)
    {φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ} (hφ : Gd φ)
    (P : Submodule ℂ (SInf F (Fin n × Fin d))) (hP : GlobalTheory.Published.ThetaSubInf M B.ψ B.emb om P) :
    ∃ T : Submodule (AlgG B M om Gd) (DG B M Gd ⧸ NrG B M om Gd N hN),
      ∀ q, q ∈ T ↔ ∃ f : M.Pol B.ψ B.emb, f.1 ∈ P ∧ iotaG B M om Gd N hN φ hφ f = q := by
  refine ⟨quotSub _ (NrG B M om Gd N hN) ((P.comap (M.Pol B.ψ B.emb).subtype).map (iotaG B M om Gd N hN φ hφ)) ?_,
    fun q => ?_⟩
  · intro A hA x hx
    obtain ⟨f, hfP, hfx⟩ := hx
    obtain ⟨f₁, he, hP'⟩ := ops_iota hstd hGd hP3 hP4 hφ A hA f
    refine ⟨f₁, hP' P hP hfP, ?_⟩
    rw [← smul_mk B M om Gd N hN A hA x, ← hfx, he]
  · rw [mem_quotSub]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
end GlobalTheory.ThetaFibMaxG
