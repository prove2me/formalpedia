-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.gaussianCellMass_of_ae_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:43.111545+00:00
-- url     : https://prove2.me/submissions/af0c5ac5-7319-4283-87cf-39c620122e25

import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
/-! Gaussian finite announcement cells with their actual scalar integrals.
This module proves a general isometry-transport interface. Its announcements
are explicit input maps: the final protocol instantiation must supply the
literal block map and its almost-everywhere intertwining identity. No
independence under an arbitrary attack or after acceptance is asserted. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
/-- Cell masses can be transported through an almost-everywhere announcement identity.
This is the required form for the literal zero-radius default. -/
private theorem gaussianCellMass_congr_ae (n : ℕ) {a b : Outcome n → C}
    (hab : a =ᵐ[volume] b) (s : ℝ) (c : C) :
    gaussianCellMass n a s c = gaussianCellMass n b s c := by
  apply integral_congr_ae
  filter_upwards [hab] with y hy
  simp only [gaussianCellDensity, hy]

set_option linter.unusedSectionVars false in
/-- Change of variables for arbitrary measurable finite announcement cells.
The identity itself remains true without a measurability hypothesis because
both integrals use the same total Bochner convention. Applications also prove
cell integrability and normalization above. -/
private theorem gaussianCellMass_comp_realIsometry (n : ℕ) (announce : Outcome n → C)
    (e : Outcome n ≃ₗᵢ[ℝ] Outcome n) (s : ℝ) (c : C) :
    gaussianCellMass n (announce ∘ e) s c = gaussianCellMass n announce s c := by
  have h := MeasureTheory.integral_comp e (gaussianCellDensity n announce s c)
  simpa only [gaussianCellMass, gaussianCellDensity, Function.comp_apply,
    gaussianDensity_realIsometry] using h
end CVQKD.Parallel.Reconciliation
end

/-! Gaussian finite announcement cells with their actual scalar integrals.
This module proves a general isometry-transport interface. Its announcements
are explicit input maps: the final protocol instantiation must supply the
literal block map and its almost-everywhere intertwining identity. No
independence under an arbitrary attack or after acceptance is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

theorem solution (n : ℕ) {a canonical : Outcome n → C}
    (e : Outcome n ≃ₗᵢ[ℝ] Outcome n)
    (ha : a =ᵐ[volume] canonical ∘ e) (s : ℝ) (c : C) :
    gaussianCellMass n a s c = gaussianCellMass n canonical s c := by
  rw [gaussianCellMass_congr_ae n ha]
  exact gaussianCellMass_comp_realIsometry n canonical e s c
