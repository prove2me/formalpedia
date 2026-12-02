-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqDer.uncurry_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:20.47355+00:00
-- url     : https://prove2.me/submissions/ed49641b-539a-40c7-853a-95a93d9b6271

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
theorem solution (r : Fin dd → C) (f : Fin dd → PS C 1 dd) :
    un1 (∑ i, MvPowerSeries.C (r i) * f i) = ∑ i, MvPowerSeries.C (r i) * un1 (f i) := by
  ext μ
  change MvPowerSeries.coeff (μ.mapDomain fun x : Fin dd => ((0 : Fin 1), x))
    (∑ i, MvPowerSeries.C (r i) * f i) =
    MvPowerSeries.coeff μ (∑ i, MvPowerSeries.C (r i) * un1 (f i))
  simp only [map_sum, MvPowerSeries.coeff_C_mul]
  rfl

#print axioms solution
