-- Prove2me | solution 1 for LevyStochCalc.Ito.Picard.lintegral_sq_gamma_lt_top_of_energy
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:02:05.084736+00:00
-- url     : https://prove2.me/submissions/eb254559-61f9-483a-961d-419fce99f323

import Definitions.hex_90.hex_b4.Def_SourceProof_e554e55fb9c1def6b7e8b55b

import Definitions.hex_c7.hex_43.Def_LevyStochCalc_Ito_PicardBieleckiContractionTight_F000
import Definitions.hex_99.hex_75.Def_LevyStochCalc_Ito_PicardBieleckiContraction_F000
import Definitions.hex_18.hex_75.Def_LevyStochCalc_Ito_PicardBieleckiNorm_F001
import Definitions.hex_08.hex_10.Def_LevyStochCalc_Ito_PicardSelfMap_F000
import Definitions.hex_e8.hex_f9.Def_LevyStochCalc_Ito_PicardStepMap_F000
import Definitions.hex_4e.hex_75.Def_LevyStochCalc_Ito_PicardStepMap_F001
import Definitions.hex_a0.hex_41.Def_LevyStochCalc_Ito_PicardStochasticLipschitz_F000
import Mathlib.Algebra.Order.Chebyshev

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Square integrability of the Picard integrands along a state process

Linear growth of the coefficients, read off the Lipschitz hypothesis by comparison with the
state `0`, turns the bounds at that single state recorded by `IsRegular` into bounds along a
state process: whenever the state has finite energy over every horizon, the drift, diffusion
and jump integrands evaluated along it are square integrable at every horizon, and a member of
the process space frozen at `T` has that energy. Composing a jointly measurable coefficient
with a measurable, respectively progressively measurable, state process supplies the matching
measurability of the integrands.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.Picard

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

theorem _root_.solution {n d : ℕ} {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {ν : MeasureTheory.Measure E}
    [MeasureTheory.SigmaFinite ν]
    (coeffs : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs n d E)
    (hReg : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs.IsRegular coeffs ν)
    {L : ℝ} (hLip : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs.IsLipschitz coeffs ν L)
    {Z : ℝ → Ω → (Fin n → ℝ)} (hZm : Measurable (Function.uncurry Z))
    (hZsq : ∀ b : ℝ, ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) b,
      ∑ i', (‖Z s ω i'‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (i : Fin n) {T' : ℝ} (hT' : 0 < T') :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
      (‖coeffs.γ s (Z s ω) e i‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤ := by
  first
  | exact Prove2MeSourceProof.h_e554e55fb9c1def6b7e8b55b
  | apply Prove2MeSourceProof.h_e554e55fb9c1def6b7e8b55b <;> assumption

