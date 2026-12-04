-- Prove2me | Theorems.hex_3f.hex_6d.Thm_GlobalTheory_BallSum_lintegral_orbit_le
-- name    : GlobalTheory.BallSum.lintegral_orbit_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:55.981345+00:00
-- url     : https://prove2.me/theorems/3f6de83e-a4d2-5bc5-907d-c286058c08ff
-- title:
--   Ball Sum: lintegral orbit le
-- statement:
--   The Ball Sum construction uses the lintegral orbit le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumKernelBallMeasureLeIntegral.lean#L95-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumKernelBallMeasureLeIntegral.lean#L95-L154

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumExpPotentialUniformBound
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBoundsStatement
import Definitions.hex_76.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLeStatement
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumKernelBallMeasureLeIntegral
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.BallSum
open ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.BallSum.lintegral_orbit_le (X : Data E r) {x y : Frame X.Ψ r} (hx : IsOrth X x) (hy : IsOrth X y)
    {A : Set (V (nd X))} (hA : MeasurableSet A) (hAO : A ⊆ OmF X x) {φ : Frame X.Ψ r → ℝ≥0∞}
    (hφ : Measurable φ) (hφB : ∀ u ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul u b) = φ u)
    (hinj : ∀ γ ∈ X.Γ, ∀ z ∈ A, ∀ z' ∈ A, ∀ b ∈ Bor X.Ψ r,
      lact γ (cpt X x z) = rmul (cpt X x z') b → γ = 1) :
    ∫⁻ z in A, ∑' γ : X.Γ, φ (lact γ.1 (cpt X x z)) ∂muF X x ≤ ∫⁻ z, φ (cpt X y z) ∂muF X y := by sorry
