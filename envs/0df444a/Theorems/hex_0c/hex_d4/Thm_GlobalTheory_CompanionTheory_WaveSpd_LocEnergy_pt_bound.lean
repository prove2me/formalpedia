-- Prove2me | Theorems.hex_0c.hex_d4.Thm_GlobalTheory_CompanionTheory_WaveSpd_LocEnergy_pt_bound
-- name    : GlobalTheory.CompanionTheory.WaveSpd.LocEnergy.pt_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:09.424303+00:00
-- url     : https://prove2.me/theorems/0cd4647a-3b0b-5a8c-8ea8-01df0ae3c942
-- title:
--   Loc Energy: pt bound
-- statement:
--   The Loc Energy construction uses the pt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyEstimateOfLengthFunction.lean#L80-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyEstimateOfLengthFunction.lean#L80-L119

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_63.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommuteStatement
import Definitions.hex_4b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupportStatement
import Definitions.hex_aa.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivativeStatement
import Definitions.hex_7a.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensitySmoothStatement
import Definitions.hex_8c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimateStatement
import Definitions.hex_c1.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.LocEnergy
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem GlobalTheory.CompanionTheory.WaveSpd.LocEnergy.pt_bound {ℓ : Mat n → ℝ} (hℓ : ContDiffOn ℝ ∞ ℓ (GLs n)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ x, deriv χ x ≤ 0) (hχ0 : ∀ x, 0 ≤ χ x)
    {u : ℝ → Mat n → W} (hu : Sm u) (A : W →L[ℝ] W)
    (hwave : ∀ s, ∀ y ∈ GLs n, dt (dt u) s y =
      (1 / 4 : ℝ) • ∑ p : Ix n, Rr (hm p) (Rt (hm p) u s) y + A (u s y))
    {C₁ C : ℝ} (r : ℝ) (hC₁ : 0 ≤ C₁) (hC : C₁ * (1 + Fintype.card (Ix n)) ≤ C)
    (hL : ∀ y ∈ GLs n, ∀ p : Ix n, |fderiv ℝ ℓ y (y * hm p)| ≤ C₁)
    (s : ℝ) {y : Mat n} (hy : y ∈ GLs n) :
    dt (fun s y => cw ℓ χ C r s y * dens u s y) s y -
        (1 / 2) * ∑ p : Ix n,
          Rr (hm p) (fun y' => cw ℓ χ C r s y' * ⟪Rt (hm p) u s y', dt u s y'⟫_ℝ) y ≤
      (‖A‖ + 1) * (cw ℓ χ C r s y * dens u s y) := by sorry
