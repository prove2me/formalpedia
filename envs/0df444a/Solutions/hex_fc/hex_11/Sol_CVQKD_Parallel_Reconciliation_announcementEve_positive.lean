-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.announcementEve_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:00.070576+00:00
-- url     : https://prove2.me/submissions/e4910f7e-efb6-43bb-9de7-755bff376d7c

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
private theorem announcementEve_integrable (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    Integrable (fun l => gaussianCellMass n announce (s l) c • σ l) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_gaussianCellMass_comp n ha hs c).aestronglyMeasurable.smul hσ)
  filter_upwards [hs0, hσ0, hσ1] with l hl h0 h1
  change ‖gaussianCellMass n announce (s l) c • σ l‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianCellMass_nonneg n announce hl c),
    show ‖σ l‖ = realTrace (σ l) from h0.traceNorm_eq, h1, mul_one]
  exact gaussianCellMass_le_one n ha hl c
end CVQKD.Parallel.Reconciliation
end

/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    Positive (announcementEveReference n announce s σ μ c) := by
  apply densityIntegral_positive (announcementEve_integrable n ha hs hs0 hσ hσ0 hσ1 c)
  filter_upwards [hs0, hσ0] with l hl h0
  exact h0.smul (gaussianCellMass_nonneg n announce hl c)
