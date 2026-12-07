-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DampedWhittakerGauge.lin_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:07.553007+00:00
-- url     : https://prove2.me/submissions/aafefd3d-cc47-4d83-8231-5c8ed2d6c21c

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DampedWhittakerGauge
theorem _root_.solution {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (m : ℝ) + 1 ≤ C * q ^ ((m : ℝ) * ε) := by
  have hl : 0 < Real.log q := Real.log_pos hq
  have hc : 0 < ε * Real.log q := mul_pos hε hl
  refine ⟨max 1 (1 / (ε * Real.log q)), by positivity, fun m => ?_⟩
  have hq0 : 0 < q := by linarith
  have he : (m : ℝ) * (ε * Real.log q) + 1 ≤ q ^ ((m : ℝ) * ε) := by
    rw [Real.rpow_def_of_pos hq0]
    have := Real.add_one_le_exp ((m : ℝ) * (ε * Real.log q))
    calc _ ≤ Real.exp ((m : ℝ) * (ε * Real.log q)) := this
      _ = _ := by congr 1; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set D := max 1 (1 / (ε * Real.log q)) with hD
  have h1 : 1 ≤ D := le_max_left _ _
  have h2 : 1 / (ε * Real.log q) ≤ D := le_max_right _ _
  have h3 : 1 ≤ D * (ε * Real.log q) := by
    have := mul_le_mul_of_nonneg_right h2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  calc (m : ℝ) + 1 ≤ D * ((m : ℝ) * (ε * Real.log q) + 1) := by nlinarith
    _ ≤ D * q ^ ((m : ℝ) * ε) := by gcongr
end GlobalTheory.CompanionTheory.DampedWhittakerGauge
