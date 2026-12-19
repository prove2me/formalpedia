-- Prove2me | solution 1 for CVQKD.Components.conjugateFiniteCopyOutcome_record
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:19.714092+00:00
-- url     : https://prove2.me/submissions/f5cad6c4-adc3-484f-b29f-52b12bf0b901

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (y : Outcome n) (i : Fin n) :
    recordCopy n (conjugateFiniteCopyOutcome n y) i = conjugateOneCopyOutcome (recordCopy n y i) := by
  apply PiLp.ext
  intro r
  rfl
