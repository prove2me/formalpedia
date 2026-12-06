-- Prove2me | solution 1 for GlobalTheory.FrameThetaCompare.posF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:01.752791+00:00
-- url     : https://prove2.me/submissions/0ea26ad2-2d24-4a1c-93cd-d55088568348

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
import Theorems.hex_db.hex_67.Thm_GlobalTheory_FrameThetaCompare_T_pos
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_FrameThetaCompare_curvDe_eq_omRh
import Theorems.hex_ab.hex_b9.Thm_GlobalTheory_FrameThetaCompare_curvDe_nonneg
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FrameThetaCompare_transfer
import Theorems.hex_0f.hex_20.Thm_GlobalTheory_FrameThetaCompare_weight_margin
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
variable {X : Data E r} (I : ThetaInputs X)
theorem solution (u : ℝ) (hu : u ≤ 2 * I.T) (x0 : Frame X.Ψ r) (z : V (nd X))
    (hz : cpt X x0 z ∈ X.dom) (ξ : Fin (nd X) → ℂ) :
    curv X x0 I.toWeights.L z ξ ≤
      curv X x0 (I.toWeights.Fp - kapW X - nd X • I.toWeights.L) z ξ - u * curvDe X x0 z ξ := by
  obtain ⟨x1, D, ho, -, h1, -, -⟩ := transfer X x0 z hz
  have h0 := IW.zero_mem_OmF X x1 ho
  have h2 := I.margin_cut x1 ho 0 h0 (D ξ)
  have h3 := curvDe_nonneg X h0 (D ξ)
  have h4 := mul_le_mul_of_nonneg_right hu h3
  have h5 := mul_nonneg (T_pos I.toWeights).le h3
  rw [← curvDe_eq_omRh X ho h0] at h2
  rw [weight_margin, curvDe, h1, h1, h1]
  unfold curvDe at *
  linarith
