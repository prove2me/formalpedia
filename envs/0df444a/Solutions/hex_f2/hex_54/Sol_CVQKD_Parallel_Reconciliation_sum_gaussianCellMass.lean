-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.sum_gaussianCellMass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:32.254765+00:00
-- url     : https://prove2.me/submissions/aba5a2ca-be60-49da-99c5-6c4e0fcea7e4

import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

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

theorem solution [Fintype C] (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : ℝ} (hs : 0 < s) :
    ∑ c, gaussianCellMass n announce s c = 1 := by
  unfold gaussianCellMass
  rw [← integral_finsetSum Finset.univ
    (fun c _ => integrable_gaussianCellDensity n ha hs c)]
  simpa only [gaussianCellDensity, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] using integral_gaussianDensity n hs
