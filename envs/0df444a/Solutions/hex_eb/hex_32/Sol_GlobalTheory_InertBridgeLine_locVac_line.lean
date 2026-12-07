-- Prove2me | solution 1 for GlobalTheory.InertBridgeLine.locVac_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:07.607865+00:00
-- url     : https://prove2.me/submissions/43706d49-07f9-47e0-9542-55d49e7fbc05

import Mathlib
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_88.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceSchwartzBruhatVacuumConditionEqSmulStatement
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_7b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearModelOppositeLagrangianUnitaryOp
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_75.hex_ea.Thm_GlobalTheory_LatVacArith_psi_symp_latAtV
import Theorems.hex_07.hex_ec.Thm_GlobalTheory_LatVac_half_mem_adicCompletionIntegers
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_LatVac_latAtV_at_stable
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_T_inertPlace_schwartzBruhat_vacuumCondition_eq_smul
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertBridgeLine
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → v ∉ X.T →
    ∀ {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σL : L →+* L) (q : ℕ) (δ : L)
      (JS : GL (Fin a') L) (JT : GL (Fin (a + a')) L) (ψL : AddChar L ℂ)
      (κ : Matrix (Fin (a + a')) (Fin a') L →+ Matrix (Fin a') (Fin (a + a')) (AE F E))
      (ιS : Formalism.UG.UJ σL (JS : Matrix (Fin a') (Fin a') L) →* UA σ G.V'.J)
      (ιT : Formalism.UG.UJ σL (JT : Matrix (Fin (a + a')) (Fin (a + a')) L) →* UA σ G.W.J),
      GlobalTheory.InertBridge.Chart σ B G v ϖ σL q δ JS JT ψL κ ιS ιT →
    ∀ ρ : Matrix (Fin (a + a')) (Fin a') L → Module.End ℂ (SB (Fin a' × Fin (a + a') → Fv F v)),
      (∀ x (m : SB (Fin a' × Fin (a + a') → Fv F v)), Acts (evFin F v) (G.M'.co.rho B.ψ (κ x))
        (m : (Fin a' × Fin (a + a') → Fv F v) → ℂ) ((ρ x m : SB (Fin a' × Fin (a + a') → Fv F v)) : (Fin a' × Fin (a + a') → Fv F v) → ℂ)) →
    ∀ s m : SB (Fin a' × Fin (a + a') → Fv F v), (s : (Fin a' × Fin (a + a') → Fv F v) → ℂ) = G.M'.vac v →
      GlobalTheory.Hk3.LocVac ρ m → ∃ c : ℂ, m = c • s := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hTr v w hin hvT L _ _ ϖ σL q δ JS JT ψL κ ιS ιT hC ρ hρ s m hs hm
  obtain ⟨unr, odd, intS, intT, hermS, hermT, hδ, psiInt, psiNe, hAt, hSurj, hLat, hPsi, hEq, hιS, hιT, hKS, hKT⟩ := hC
  obtain ⟨-, -, θ, hθ, hvac⟩ := hTr.geo.hM'.vac v
  have h2 : evFin F v (⅟(2 : AF F)) ∈ v.adicCompletionIntegers F := by
    have h2e : evFin F v (⅟(2 : AF F)) = algebraMap F (Fv F v) (2 : F)⁻¹ := by
      show evFin F v (algebraMap F (AF F) 2⁻¹) = _
      exact AlgHom.commutes _ _
    rw [h2e]
    exact GlobalTheory.LatVac.half_mem_adicCompletionIntegers F v (hTr.base.inert v w hin).1
  have hone : ∀ γ ∈ latAtV G.V' G.W v, B.ψ (⅟(2 : AF F) * symp (cA σ) (inclR (F := F) (AF F) (θ : E))
      (incM F G.V'.J) (incM F G.W.J) γ γ) = 1 := fun γ hγ =>
    GlobalTheory.LatVacArith.psi_symp_latAtV σ B G.V' G.W _ _ _ _ hTr.base hTr.geo.hV' hTr.geo.hW v θ _ h2 γ hγ γ hγ
  have hm' : ∀ γ ∈ latAtV G.V' G.W v, Acts (evFin F v) (G.M'.co.rho B.ψ γ) (m : (Fin a' × Fin (a + a') → Fv F v) → ℂ)
      (B.ψ (⅟(2 : AF F) * symp (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F G.V'.J) (incM F G.W.J) γ γ) •
        (m : (Fin a' × Fin (a + a') → Fv F v) → ℂ)) := by
    intro γ hγ
    rw [hone γ hγ, one_smul]
    obtain ⟨x, rfl⟩ := hSurj γ ((GlobalTheory.LatVac.latAtV_at_stable G.V' G.W v).1 γ hγ)
    have hx := (hLat x).2 hγ
    have h := hρ x m
    rwa [hm x hx] at h
  obtain ⟨c, hc⟩ := GlobalTheory.T.inertPlace_schwartzBruhat_vacuumCondition_eq_smul F E σ B a a' G X om om' hTr v w hin θ hθ hvac m m.2 hm'
  refine ⟨c, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, hs]
  exact hc
end GlobalTheory.InertBridgeLine
