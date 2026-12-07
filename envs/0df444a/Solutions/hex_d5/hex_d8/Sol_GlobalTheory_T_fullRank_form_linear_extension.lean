-- Prove2me | solution 1 for GlobalTheory.T.fullRank_form_linear_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:24.438584+00:00
-- url     : https://prove2.me/submissions/f855b322-d0e8-4084-99df-66018d2f241b

import Mathlib
import Definitions.hex_fb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankFormLinearExtension
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_20.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankFormLinearExtensionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a9.hex_d4.Thm_GlobalTheory_FullRankLocalForm_formP
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ)
    (F : (Matrix (Fin n) (Fin d) k → ℂ) → Matrix (Fin n) (Fin d) k → ℂ)
    (Bf : GlobalTheory.FullRankCoinv.fullRk k n d →ₗ[ℂ] GlobalTheory.FullRankCoinv.fullRk k n d →ₗ⋆[ℂ] ℂ),
    (∀ Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ Ψ' ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ c : ℂ, F (c • Ψ + Ψ') = c • F Ψ + F Ψ') →
    (∀ Ψ₁ Ψ₂ : GlobalTheory.FullRankCoinv.fullRk k n d, (∀ Y, Ψ₂.1 Y ≠ 0 → F Ψ₁.1 Y = 0) → Bf Ψ₁ Ψ₂ = 0) →
    ∃ Λ : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ₁ Ψ₂ : GlobalTheory.FullRankCoinv.fullRk k n d,
      Bf Ψ₁ Ψ₂ = Λ (fun Y => F Ψ₁.1 Y * (starRingEnd ℂ) (Ψ₂.1 Y)) := by
  first | exact @GlobalTheory.FullRankLocalForm.formP | exact GlobalTheory.FullRankLocalForm.formP | (intros; apply GlobalTheory.FullRankLocalForm.formP <;> assumption)
end _root_.GlobalTheory.T
