-- Prove2me | solution 1 for GlobalTheory.FibreLinear.slice_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:39.189089+00:00
-- url     : https://prove2.me/submissions/17852cc0-614e-4361-b73b-923dda2715a7

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
import Theorems.hex_ec.hex_dd.Thm_GlobalTheory_FibreLinear_sliceData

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
theorem _root_.solution {ρ e d : ℕ}
    [MeasurableSpace (Matrix (Fin e) (Fin d) k)] [BorelSpace (Matrix (Fin e) (Fin d) k)]
    (μ : Measure (Matrix (Fin e) (Fin d) k)) [μ.IsAddHaarMeasure]
    (Θ : fullRk k (ρ + e) d) (Y₁ : Matrix (Fin ρ) (Fin d) k) :
    Integrable (fun Y₂ => Θ.1 (stack (Y₁, Y₂))) μ := by
  obtain ⟨h1, -, -⟩ := sliceData Θ.1 Θ.2.1
  exact (h1 Y₁).1.continuous.integrable_of_hasCompactSupport (h1 Y₁).2
end GlobalTheory.FibreLinear
