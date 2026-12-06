-- Prove2me | solution 1 for GlobalTheory.ThK.UnipInv.isCT_unip_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:33.931354+00:00
-- url     : https://prove2.me/submissions/1f993417-8267-47e8-9a8c-715b6361d7c1

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLeftUnipotentInvariant
import Theorems.hex_84.hex_03.Thm_GlobalTheory_ThK_UnipInv_average_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
open MeasureTheory
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipInv
namespace GlobalTheory.ThK.UnipInv
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n₁ : ℕ} {Y : Spc F E n} {H : Plane E n n₁}, (∃ (μ : Measure (unip σ Y H)) (𝓕 : Set (unip σ Y H)), μ.IsHaarMeasure ∧ IsFundamentalDomain ((ratU σ Y.J).subgroupOf (unip σ Y H)) 𝓕 μ ∧ μ 𝓕 = 1) →
    ∀ {f c : UA σ Y.J → ℂ}, IsCT (W := Y) H f c → ∀ u ∈ unip σ Y H, ∀ h, c (u * h) = c h := by
  intro F E _ _ _ _ _ σ n n₁ Y H ⟨μ, 𝓕, hμ, hF, h1⟩ f c hc u hu h
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI : IsTopologicalGroup (UA σ Y.J) := inferInstance
  haveI : BorelSpace (UA σ Y.J) := ⟨rfl⟩
  exact average_mul_left (unip σ Y H) (ratU σ Y.J) μ 𝓕 hμ hF h1 f c hc u hu h
end GlobalTheory.ThK.UnipInv
