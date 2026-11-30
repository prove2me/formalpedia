-- Prove2me | solution 1 for GlobalTheory.FibreLinear.fibre_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:33.776691+00:00
-- url     : https://prove2.me/submissions/4640c50f-729d-4711-9114-6e40849bae1a

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_FibreLinear_integral_mem
import Theorems.hex_e4.hex_28.Thm_GlobalTheory_FibreLinear_slice_integrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
namespace GlobalTheory.FibreLinear
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ρ e d : ℕ)
    [MeasurableSpace (Matrix (Fin e) (Fin d) k)] [BorelSpace (Matrix (Fin e) (Fin d) k)]
    (μ : Measure (Matrix (Fin e) (Fin d) k)) [μ.IsAddHaarMeasure],
    ∃ P : fullRk k (ρ + e) d →ₗ[ℂ] fullRk k ρ d, ∀ (Θ : fullRk k (ρ + e) d) (Y₁ : Matrix (Fin ρ) (Fin d) k),
      (P Θ).1 Y₁ = ∫ Y₂, Θ.1 ((Matrix.fromRows Y₁ Y₂).submatrix finSumFinEquiv.symm id) ∂μ := by
  intro k _ _ _ _ ρ e d _ _ μ _
  refine ⟨{ toFun := fun Θ => ⟨_, GlobalTheory.FibreLinear.integral_mem μ Θ⟩
            map_add' := ?_
            map_smul' := ?_ }, fun Θ Y₁ => rfl⟩
  · intro Θ Θ'
    apply Subtype.ext
    funext Y₁
    exact integral_add (GlobalTheory.FibreLinear.slice_integrable μ Θ Y₁) (GlobalTheory.FibreLinear.slice_integrable μ Θ' Y₁)
  · intro c Θ
    apply Subtype.ext
    funext Y₁
    exact integral_smul c _
end GlobalTheory.FibreLinear
