-- Prove2me | solution 1 for GlobalTheory.FibreLinear.sliceData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:53:39.64702+00:00
-- url     : https://prove2.me/submissions/30c72413-8a94-4308-ad9d-034a8c9f1923

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
import Theorems.hex_b8.hex_49.Thm_GlobalTheory_FibreLinear_slice_props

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
open GlobalTheory GlobalTheory.FibreLinear
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] GlobalTheory.FibreLinear.t2Space_of_isNonarchimedeanLocalField'
namespace GlobalTheory.FibreLinear
theorem _root_.solution {ρ e d : ℕ} (Θ : Matrix (Fin (ρ + e)) (Fin d) k → ℂ)
    (hΘ : Θ ∈ GlobalTheory.WeilM.SB (Matrix (Fin (ρ + e)) (Fin d) k)) :
    (∀ Y₁, IsLocallyConstant (fun Y₂ => Θ (stack (Y₁, Y₂))) ∧ HasCompactSupport (fun Y₂ => Θ (stack (Y₁, Y₂)))) ∧
      IsLocallyConstant (fun Y₁ => fun Y₂ => Θ (stack (Y₁, Y₂))) ∧
      ∃ K : Set (Matrix (Fin ρ) (Fin d) k), IsCompact K ∧ ∀ Y₁, Y₁ ∉ K → ∀ Y₂, Θ (stack (Y₁, Y₂)) = 0 := by
  have hlc : IsLocallyConstant (Θ ∘ stackHomeo (k := k) ρ e d) := hΘ.1.comp_continuous (stackHomeo ρ e d).continuous
  have hcs : HasCompactSupport (Θ ∘ stackHomeo (k := k) ρ e d) := hΘ.2.comp_homeomorph _
  obtain ⟨h1, h2, h3⟩ := slice_props hlc hcs
  exact ⟨h1, h2, ⟨_, hcs.isCompact.image continuous_fst, h3⟩⟩
end GlobalTheory.FibreLinear
