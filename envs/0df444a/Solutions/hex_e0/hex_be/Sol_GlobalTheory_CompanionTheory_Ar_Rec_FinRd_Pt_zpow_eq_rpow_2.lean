-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt.zpow_eq_rpow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:04:42.865929+00:00
-- url     : https://prove2.me/submissions/2b9d645e-a1d5-4a2f-9731-fb0abff20808

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_71.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartnerPointIntegralModel
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NaturalOfChartIndep
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt
open scoped NormedField Valued
variable {p : ℕ} [hp : Fact p.Prime]
theorem _root_.solution {b : ℝ} (hb : 0 < b) {n m : ℤ} (h : b ^ n = (p : ℝ)⁻¹) :
    b ^ m = (p : ℝ) ^ (-((m : ℝ) / (n : ℝ))) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [zpow_zero] at h
    have := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hb' : b = (p:ℝ) ^ (-(1 / (n:ℝ))) := by
    have h1 : (b ^ n : ℝ) = b ^ (n:ℝ) := (Real.rpow_intCast b n).symm
    have e : b = (b ^ (n:ℝ)) ^ (1/(n:ℝ)) := by
      rw [← Real.rpow_mul hb.le, mul_one_div_cancel hnr, Real.rpow_one]
    rw [e, ← h1, h, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
  rw [← Real.rpow_intCast, hb', ← Real.rpow_mul hp0.le]
  congr 1
  ring
