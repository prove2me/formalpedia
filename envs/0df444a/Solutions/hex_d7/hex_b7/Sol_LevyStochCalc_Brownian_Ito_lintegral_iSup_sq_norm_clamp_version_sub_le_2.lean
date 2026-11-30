-- Prove2me | solution 2 for LevyStochCalc.Brownian.Ito.lintegral_iSup_sq_norm_clamp_version_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:17:23.682434+00:00
-- url     : https://prove2.me/submissions/6333dc6c-4d3a-421e-936b-70717818b9c5

import Definitions.hex_ba.hex_d9.Def_SourceProof_e9ca47f3989207170842a61a

import Definitions.hex_d6.hex_c6.Def_LevyStochCalc_Ito_ItoFormulaUnboundedClamp_F000
import Definitions.hex_2e.hex_69.Def_LevyStochCalc_Ito_ItoFormulaUnboundedClamp_F001
import Definitions.hex_5a.hex_de.Def_LevyStochCalc_Ito_ItoFormulaUnboundedClamp_F002
import Definitions.hex_df.hex_59.Def_LevyStochCalc_Ito_ItoFormulaUnboundedIntegrands_F000
import Definitions.hex_3f.hex_06.Def_LevyStochCalc_Ito_ItoFormulaUnboundedIntegrands_F001
import Definitions.hex_f9.hex_96.Def_LevyStochCalc_Ito_ItoFormulaUnboundedLimit_F000
import Definitions.hex_4c.hex_07.Def_LevyStochCalc_Ito_ItoFormulaUnboundedLimit_F001
import Definitions.hex_db.hex_8a.Def_LevyStochCalc_Ito_VectorItoVersionSup_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Continuous versions for unbounded coefficients

Clamping the coefficients at level `j` gives a vector Itô process with bounded coefficients, hence
a continuous version. The window supremum of the difference of two such versions is controlled by
the clamping mesh, so along levels whose meshes are summable the versions converge uniformly on
each window.

## Main statements

* `LevyStochCalc.Brownian.Ito.lintegral_iSup_sq_norm_clamp_version_sub_le` — the window supremum
  of the difference of two clamped versions, in terms of the clamping mesh.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open LevyStochCalc.Brownian.Multidim
open scoped NNReal ENNReal

universe u

section ClampSup

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n d : ℕ} (W : Multidim.MultidimBrownianMotion P d)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ)

include hcoord in

theorem _root_.solution     {H : Fin n → Fin d → Ω → ℝ → ℝ}
    {hm : ∀ p k, Measurable (Function.uncurry (H p k))}
    {hpg : ∀ p k, Probability.ProgressivelyMeasurable ℱ (H p k)}
    {X₀ : Ω → Fin n → ℝ} {b : Fin n → Ω → ℝ → ℝ}
    (hbm : ∀ p, Measurable (Function.uncurry (b p)))
    {j j' : ℕ} {Xj Xj' : ℝ → Ω → Fin n → ℝ}
    (hXj : IsVectorItoVersion W ℱ hcoord (clampCoeff H j)
      (fun p k => measurable_clampCoeff hm j p k)
      (fun p k => progressivelyMeasurable_clampCoeff hpg j p k)
      (fun p k T' hT' => energy_clampCoeff_lt_top j p k T' hT')
      X₀ (clampDrift b j) Xj)
    (hXj' : IsVectorItoVersion W ℱ hcoord (clampCoeff H j')
      (fun p k => measurable_clampCoeff hm j' p k)
      (fun p k => progressivelyMeasurable_clampCoeff hpg j' p k)
      (fun p k T' hT' => energy_clampCoeff_lt_top j' p k T' hT')
      X₀ (clampDrift b j') Xj')
    {T : ℝ} (hT : 0 < T) :
    ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ) T, (‖Xj' (t : ℝ) ω - Xj (t : ℝ) ω‖₊ : ℝ≥0∞)) ^ 2 ∂P
      ≤ 32 * (n : ℝ≥0∞) ^ 2 * (clampMesh P H b T j + clampMesh P H b T j') := by
  first
  | exact Prove2MeSourceProof.h_e9ca47f3989207170842a61a
  | apply Prove2MeSourceProof.h_e9ca47f3989207170842a61a <;> assumption

