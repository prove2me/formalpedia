-- Prove2me | Theorems.hex_2d.hex_c1.Thm_GlobalTheory_LogRInt_uniform_bound
-- name    : GlobalTheory.LogRInt.uniform_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:02:32.975095+00:00
-- url     : https://prove2.me/theorems/2dc132aa-976d-508a-94cb-2564b125347a
-- title:
--   Log RInt: uniform bound
-- statement:
--   The Log RInt construction uses the uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularIntegralBoundaryPotential.lean#L20-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularIntegralBoundaryPotential.lean#L20-L78

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularIntegralBoundaryPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O GlobalTheory.LogResCurv
open scoped ENNReal
open GlobalTheory GlobalTheory.LogRInt

theorem GlobalTheory.LogRInt.uniform_bound (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ)
    (hS : IsBoundarySetting A α Λ σ c)
    (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y)
    (hB : IsProjective B) (μ : Y → X) (hμ : HoloMap B A μ)
    (hint : ∀ i, interior {y | σ i (μ y) (μ y) = 0} = ∅)
    (w : ℕ → X → ℝ) (K : ℝ) (hw : ∀ R, A.Smooth (w R)) (hwp : ∀ R, IsPsh A (α + LocPot.ofFun (w R)))
    (hwb : ∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) :
    ∃ C : ℝ, ∀ R, MIntegrable B (fun _ => (α + LocPot.ofFun (w R)).pullback μ hμ.1)
        (GlobalTheory.Mean4O.cut (μ ⁻¹' boundary σ) Set.univ
          fun y => Real.log (Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y))) ∧
      mInt B (fun _ => (α + LocPot.ofFun (w R)).pullback μ hμ.1)
        (GlobalTheory.Mean4O.cut (μ ⁻¹' boundary σ) Set.univ
          fun y => Real.log (Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y))) ≤ C := by sorry
