-- Prove2me | solution 1 for CVQKD.SecondSimplification.softDensity_domination_subnormal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:09.914098+00:00
-- url     : https://prove2.me/submissions/6abcb1bd-7c03-4d50-b4c6-fed7c8e03568

import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_ce.hex_58.Def_CVQKD_Parallel_Reconciliation_PrehashTransport
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_74.hex_e9.Thm_CVQKD_Parallel_Reconciliation_fullCell_domination
import Theorems.hex_a0.hex_98.Thm_CVQKD_Parallel_Reconciliation_gaussianCellMass_announce
import Theorems.hex_b5.hex_43.Thm_CVQKD_SecondSimplification_gaussianEveReference_integrable_subnormal
import Theorems.hex_b9.hex_eb.Thm_CVQKD_SecondSimplification_gaussianEveReference_positive_subnormal
import Theorems.hex_7b.hex_75.Thm_CVQKD_SecondSimplification_gaussianEve_announcement_cell_subnormal

noncomputable section

/-! Actual soft announcements and finite public leakage for subnormalised
positive references. Seed laws and the parameter measure remain probabilities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (A : ℝ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => w (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (z : RawTargets n) (c : Announcement n q) :
    operator (densityIntegral (softDensity n hn q w z c) (recordMeasure n)) ≤
      (A / (2 : ℝ) ^ (2 * n)) • operator (softReference n hn q s σ μ c) := by
  let k : Outcome n → ℝ := fun y => if announce n hn q z y = c then 1 else 0
  have hc : MeasurableSet {y : Outcome n | announce n hn q z y = c} :=
    (measurableSet_singleton c).preimage (measurable_announce n hn q z)
  have hk : Measurable k := Measurable.ite hc measurable_const measurable_const
  have hk0 : ∀ y, 0 ≤ k y := by intro y; dsimp [k]; split_ifs <;> norm_num
  have hk1 : ∀ y, k y ≤ 1 := by intro y; dsimp [k]; split_ifs <;> norm_num
  have hout := fullCell_domination k hk hk0 hk1 hwi hwp
    (gaussianEveReference_integrable_subnormal n hs hs0 hσ hσ0 hσ1)
    (gaussianEveReference_positive_subnormal n hs hs0 hσ hσ0 hσ1) A hdom
  have href : densityIntegral (selectedDensity k (gaussianEveReference n s σ μ)) volume =
      softReference n hn q s σ μ c := by
    have he : selectedDensity k (gaussianEveReference n s σ μ) =
        {y | announce n hn q z y = c}.indicator (gaussianEveReference n s σ μ) := by
      funext y
      by_cases hy : announce n hn q z y = c <;> simp [selectedDensity, k, hy]
    rw [he, gaussianEve_announcement_cell_subnormal n (measurable_announce n hn q z) hs hs0 hσ hσ0 hσ1]
    apply densityIntegral_congr_ae
    exact Eventually.of_forall fun l => by
      simp only [gaussianCellMass_announce, referenceMass]
  rw [href] at hout
  have hi : Integrable (fun xy : Records n => k xy.2 • w xy) (recordMeasure n) :=
    selectedDensity_integrable (hk.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun xy => hk0 xy.2))
      (Eventually.of_forall (fun xy => hk1 xy.2)) hwi
  have hp : ∀ᵐ xy ∂recordMeasure n, Positive (k xy.2 • w xy) :=
    hwp.mono fun xy h => h.smul (hk0 xy.2)
  have he : softDensity n hn q w z c =
      (fun xy => ((2 : ℝ) ^ (2 * n))⁻¹ • (k xy.2 • w xy)) := by
    funext xy
    by_cases hxy : announce n hn q z xy.2 = c <;> simp [softDensity, k, hxy]
  rw [he, densityIntegral_smul hi hp (by positivity), map_smul]
  have h := smul_le_smul_of_nonneg_left hout (by positivity : 0 ≤ ((2 : ℝ) ^ (2 * n))⁻¹)
  simpa only [fullCell, recordMeasure, smul_smul, div_eq_mul_inv, mul_comm] using h
