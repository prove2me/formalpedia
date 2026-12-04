-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.agree_exp_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:52.35002+00:00
-- url     : https://prove2.me/submissions/eaf246ed-ec30-4f41-9667-135806edc723

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_97.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereRegularizationLogLogBoundStatement
import Definitions.hex_8b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionDifferenceTelescopingIntegralStatement
import Definitions.hex_bd.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TendstoLimUnderOfCauchyRate
import Definitions.hex_72.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LimRateMulLogSqLe
import Definitions.hex_64.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbsCoeffProdXLeOne
import Definitions.hex_94.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {s : ℝ} (hs : 0 < s) : Real.exp (-(s ^ 2)⁻¹) ≤ s ^ 2 := by
  have hx : 0 < (s ^ 2)⁻¹ := by positivity
  have h1 : (s ^ 2)⁻¹ ≤ Real.exp ((s ^ 2)⁻¹) := by linarith [Real.add_one_le_exp ((s ^ 2)⁻¹)]
  rw [Real.exp_neg]
  calc (Real.exp (s ^ 2)⁻¹)⁻¹ ≤ ((s ^ 2)⁻¹)⁻¹ := inv_anti₀ hx h1
    _ = s ^ 2 := inv_inv _
end GlobalTheory.CompanionTheory.Ar.PB
