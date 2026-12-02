-- Prove2me | solution 1 for GlobalTheory.FrameThetaCompare.bdd_of_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:08:30.939501+00:00
-- url     : https://prove2.me/submissions/ec434348-14eb-467b-9d5e-13a5bd6dab56

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_cd.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfA
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_8d.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantFamilyNorms
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_CurvatureFamilyNorm
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BorelDiagNeZero
import Definitions.hex_7a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PhlaBlockWtCpt
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BasePsiLeviLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.CurvatureFamilyNorm
open GlobalTheory GlobalTheory.FrameThetaCompare
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FrameThetaCompare
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (i : ℕ)
    {ph : Frame X.Ψ r → ℝ} (h0 : ∀ x ∈ X.dom, 0 ≤ ph x)
    (h : ∃ C : ℝ, ∀ x ∈ X.dom, X.pnorm la P x ≤ Real.exp (-(i * (ph x - C)))) :
    ∃ C : ℝ, ∀ x ∈ X.dom, X.pnorm la P x ≤ C := by
  obtain ⟨C, h⟩ := h
  refine ⟨Real.exp (i * C), fun x hx => (h x hx).trans (Real.exp_le_exp.2 ?_)⟩
  have : 0 ≤ (i : ℝ) * ph x := mul_nonneg (Nat.cast_nonneg _) (h0 x hx)
  linarith
end GlobalTheory.FrameThetaCompare
