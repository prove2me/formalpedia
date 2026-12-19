-- Prove2me | solution 1 for CVQKD.Discrete.fieldPrice_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:09.567346+00:00
-- url     : https://prove2.me/submissions/ff75cf9a-cdae-4e75-92b9-414e801a92bf

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_18.hex_b0.Thm_CVQKD_Discrete_fieldPrice_formula

noncomputable section

/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}

theorem solution (s h a : ℝ) (U : ModeUnitary n) (x y : Outcome n) :
    fieldPrice s h a (WithLp.ofLp (outcomeAction n U y)) (WithLp.ofLp (outcomeAction n U x)) =
    fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) := by
  rw [fieldPrice_formula, fieldPrice_formula, (outcomeAction n U).norm_map,
    (outcomeAction n U).norm_map, (outcomeAction n U).inner_map_map]
