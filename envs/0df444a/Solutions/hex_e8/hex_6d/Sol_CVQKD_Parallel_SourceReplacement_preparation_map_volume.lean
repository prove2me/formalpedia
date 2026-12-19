-- Prove2me | solution 1 for CVQKD.Parallel.SourceReplacement.preparation_map_volume
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:44.599145+00:00
-- url     : https://prove2.me/submissions/0d410e4b-94b1-454f-904c-1ff56a9afb90

import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Exact ordinary-volume record law and its real change of variables to the
manuscript's normalized Gaussian modulation law. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (p : Parameter) :
    Measure.map (preparation n p) volume =
      ENNReal.ofReal ((p.val ^ (2 * n))⁻¹) • (volume : Measure (Outcome n)) := by
  have hd : (preparationEquiv n p).toLinearMap.det ≠ 0 := by
    intro h
    have ha := preparation_abs_det n p
    rw [h, abs_zero] at ha
    exact (pow_pos p.pos (2 * n)).ne' ha.symm
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Outcome n)) hd
  simp only [abs_inv, preparation_abs_det] at h
  convert h using 1
  rfl
