-- Prove2me | Theorems.hex_18.hex_a3.Thm_GlobalTheory_InterpCurv_weightProfile_bounds
-- name    : GlobalTheory.InterpCurv.weightProfile_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:25:58.977032+00:00
-- url     : https://prove2.me/theorems/18a3bf56-76a8-4989-a65a-a0a0f3989280
-- title:
--   Interp Curv: weight Profile bounds
-- statement:
--   The Interp Curv construction uses the weight Profile bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricGradientFormBound.lean#L51-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricGradientFormBound.lean#L51-L105

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormulaStatement
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBoundsStatement
import Definitions.hex_cc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBoundsStatement
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound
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
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.weightProfile_bounds {Cμ κ : ℝ} {χ : ℝ → ℝ} (hC : 0 ≤ Cμ) (hκ : 2 * Cμ + 2 < κ)
    (hχ : IsCutoff χ) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ L : ℝ, 1 / 2 ≤ L → ∀ u : ℝ, 1 ≤ u →
      ContDiffAt ℝ 2 (weightProfile χ κ L t) u ∧ 0 ≤ weightProfile χ κ L t u ∧
      weightProfile χ κ L t u < 1 ∧
      |deriv (weightProfile χ κ L t) u| + |deriv (deriv (weightProfile χ κ L t)) u| ≤
        K₁ * (1 - weightProfile χ κ L t u) ∧
      |deriv (weightProfile χ κ L t) u| + |deriv (deriv (weightProfile χ κ L t)) u| ≤
        K₁ * (weightProfile χ κ L t u + Real.exp (-Cμ * u) * (1 - weightProfile χ κ L t u)) ∧
      deriv (weightProfile χ κ L t) u ^ 2 ≤ K₁ * weightProfile χ κ L t u *
        (weightProfile χ κ L t u + Real.exp (-Cμ * u) * (1 - weightProfile χ κ L t u)) := by sorry
