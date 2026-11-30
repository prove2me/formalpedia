-- Prove2me | solution 1 for GlobalTheory.CurvRemainder.ell_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:53.871534+00:00
-- url     : https://prove2.me/submissions/27d310d4-95da-49e7-aede-5022e8d76341

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]
namespace GlobalTheory.CurvRemainder
theorem _root_.solution {a b σ ρ N K l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρ : 0 ≤ ρ) (hba : ρ * b ≤ a) (h1 : |l| ≤ K * N ^ 2 * (σ + ρ * (1 - σ)))
    (h2 : |l| ≤ K * N ^ 2 * (1 - σ)) :
    |(a - b) * l| ≤ 2 * |K| * N ^ 2 * ((1 - σ) * a + σ * b) := by
  have h1σ : 0 ≤ 1 - σ := by linarith
  have hs : 0 ≤ σ + ρ * (1 - σ) := by positivity
  have hK1 : K * N ^ 2 * (1 - σ) ≤ |K| * N ^ 2 * (1 - σ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg N)) h1σ
  have hK2 : K * N ^ 2 * (σ + ρ * (1 - σ)) ≤ |K| * N ^ 2 * (σ + ρ * (1 - σ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg N)) hs
  have e1 : a * |l| ≤ a * (|K| * N ^ 2 * (1 - σ)) := mul_le_mul_of_nonneg_left (h2.trans hK1) ha
  have e2 : b * |l| ≤ b * (|K| * N ^ 2 * (σ + ρ * (1 - σ))) :=
    mul_le_mul_of_nonneg_left (h1.trans hK2) hb
  have hKN : 0 ≤ |K| * N ^ 2 := by positivity
  have e3 : |K| * N ^ 2 * ((1 - σ) * (ρ * b)) ≤ |K| * N ^ 2 * ((1 - σ) * a) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hba h1σ) hKN
  have e4 : 0 ≤ |K| * N ^ 2 * ((1 - σ) * a) := mul_nonneg hKN (mul_nonneg h1σ ha)
  have e5 : 0 ≤ |K| * N ^ 2 * (σ * b) := mul_nonneg hKN (mul_nonneg hσ0 hb)
  have hab : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul]
  calc |a - b| * |l| ≤ (a + b) * |l| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    _ = a * |l| + b * |l| := by ring
    _ ≤ 2 * |K| * N ^ 2 * ((1 - σ) * a + σ * b) := by linarith
end GlobalTheory.CurvRemainder
