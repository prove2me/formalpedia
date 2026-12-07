-- Prove2me | solution 1 for GlobalTheory.T.sum_transgression_densities_partition_unity_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:27:48.990218+00:00
-- url     : https://prove2.me/submissions/8717db00-dcdf-4f9f-a1e5-1d6e5781573f

import Mathlib
import Definitions.hex_21.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransgressionDensitiesPartitionUnityEqZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_00.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTransgressionDensitiesPartitionUnityEqZeroStatement
import Theorems.hex_42.hex_48.Thm_GlobalTheory_GoodTop_sum_corrDens_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H H₀ : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), ∀ {ι : Type} [Fintype ι] (ρ : ι → CxPts X.str σ → ℝ), (∀ i y, CInfAt (ρ i) y) → (∀ y, ∑ i, ρ i y = 1) → ∀ (c : AlgChart X.str σ X.dim) (y : CxPts X.str σ), y ∈ c.e.source → ∑ i, corrDens E H₀ H (ρ i) c y = 0 := by
  first | exact @GlobalTheory.GoodTop.sum_corrDens_eq_zero | exact GlobalTheory.GoodTop.sum_corrDens_eq_zero | (intros; apply GlobalTheory.GoodTop.sum_corrDens_eq_zero <;> assumption)
end _root_.GlobalTheory.T
