-- Prove2me | solution 1 for GlobalTheory.T.restricted_tensor_schwartz_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:19:49.374909+00:00
-- url     : https://prove2.me/submissions/f9de3d74-f25c-44d6-8cfd-bf07b237b419

import Mathlib
import Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzFunction
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzFunctionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_e0.hex_95.Thm_GlobalTheory_ThK_FunFin_thetaIntegral_fin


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
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ (f : SInf F (Fin a × Fin (a + a'))) (φ : ∀ v : Pl F, (Fin a × Fin (a + a') → Fv F v) → ℂ)
      (h : UA σ G.W.J) (v : Pl F), (∀ w, φ w ∈ SB _) → (∀ᶠ w in cofinite, φ w = G.M.vac w) →
      (∀ p ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ q ∈ SB (Fin a × Fin (a + a') → Fv F v),
        G.M.I om (pure f (Function.update φ v (p + q))) h =
          G.M.I om (pure f (Function.update φ v p)) h + G.M.I om (pure f (Function.update φ v q)) h) ∧
      (∀ c : ℂ, ∀ p ∈ SB (Fin a × Fin (a + a') → Fv F v),
        G.M.I om (pure f (Function.update φ v (c • p))) h = c * G.M.I om (pure f (Function.update φ v p)) h) ∧
      ∀ g ∈ UAt σ G.V (evFin F v), ∀ p ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ p₁ ∈ SB (Fin a × Fin (a + a') → Fv F v),
        Acts (evFin F v) (om (g, 1)) p p₁ →
        G.M.I om (pure f (Function.update φ v p₁)) h = G.M.I om (pure f (Function.update φ v p)) h := by
  first | exact @GlobalTheory.ThK.FunFin.thetaIntegral_fin | exact GlobalTheory.ThK.FunFin.thetaIntegral_fin | (intros; apply GlobalTheory.ThK.FunFin.thetaIntegral_fin <;> assumption)
end _root_.GlobalTheory.T
