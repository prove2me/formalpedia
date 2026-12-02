-- Prove2me | solution 1 for GlobalTheory.UHContSmooth.smoothOnH_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:11:59.490446+00:00
-- url     : https://prove2.me/submissions/65b5d11b-5f7a-4466-9738-ae69a49d2bc3

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
import Theorems.hex_a1.hex_b8.Thm_GlobalTheory_UHContSmooth_exists_contDiff_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.UHContSmooth
variable {n : ℕ}
namespace GlobalTheory.UHContSmooth
theorem _root_.solution : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ → Matrix ι ι ℂ), H * H = 1 → ρ 1 = 1 →
    (∀ g ∈ PI.UpqRep.UH H, ∀ h ∈ PI.UpqRep.UH H, ρ (g * h) = ρ g * ρ h) →
    (∀ i j, ContinuousOn (fun g => ρ g i j) (PI.UpqRep.UH H)) →
    ∀ i j, PI.UpqRep.SmoothOnH H (fun g => ρ g i j) := by
  intro n ι _ _ H ρ hH h1 hmul hcont i j x₀ _
  obtain ⟨U, F, hU, hx, hF, hFe⟩ := exists_contDiff_entry hH h1 hmul hcont i j x₀
  exact ⟨U, F, hU, hx, hF.contDiffOn, hFe⟩
end GlobalTheory.UHContSmooth
