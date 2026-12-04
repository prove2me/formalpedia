-- Prove2me | Theorems.hex_2d.hex_ed.Thm_GlobalTheory_PeakOrbit_testFn_rmul
-- name    : GlobalTheory.PeakOrbit.testFn_rmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:17.838424+00:00
-- url     : https://prove2.me/theorems/2ded34c5-d348-50b5-8386-449923cb9937
-- title:
--   Peak Orbit: test Fn rmul
-- statement:
--   The Peak Orbit construction uses the test Fn rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeakExtensionVanishOtherOrbitPoints.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeakExtensionVanishOtherOrbitPoints.lean#L47-L56

import Mathlib
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
import Definitions.hex_08.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_VanishAtSStatementPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_e7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeakExtensionVanishOtherOrbitPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
  Topology Filter Metric
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.PeakOrbit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PeakOrbit.testFn_rmul (X : Data E r) {la : Wt X.Ψ r} {P : Frame X.Ψ r → ℂ} (hP : IsBEq X la P)
    {Ψ : Frame X.Ψ r → ℝ≥0∞} (hΨ : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Ψ (rmul y b) = Ψ y)
    {y : Frame X.Ψ r} (hy : y ∈ X.dom) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    testFn X la P Ψ (rmul y b) = testFn X la P Ψ y := by sorry
