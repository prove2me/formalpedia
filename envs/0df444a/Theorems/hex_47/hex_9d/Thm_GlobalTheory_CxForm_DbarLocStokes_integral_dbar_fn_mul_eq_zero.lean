-- Prove2me | Theorems.hex_47.hex_9d.Thm_GlobalTheory_CxForm_DbarLocStokes_integral_dbar_fn_mul_eq_zero
-- name    : GlobalTheory.CxForm.DbarLocStokes.integral_dbar_fn_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:36:38.227862+00:00
-- url     : https://prove2.me/theorems/479d39de-0043-5281-8ca0-6cba4c1d1e01
-- title:
--   Dbar Loc Stokes: integral dbar fn mul eq zero
-- statement:
--   The Dbar Loc Stokes construction uses the integral dbar fn mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokes.lean#L51-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokes.lean#L51-L99

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChartStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZeroStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokes
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DbarLocStokes
open GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas

theorem GlobalTheory.CxForm.DbarLocStokes.integral_dbar_fn_mul_eq_zero : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (γ : A.Fld) (χ : M → ℝ) (i : A.ι), A.IsForm γ → A.SmoothOn univ (fun y => (χ y : ℂ)) → tsupport χ ⊆ (A.e i).source → A.integral (A.dbar (A.fn χ * γ)) = 0 := by sorry
