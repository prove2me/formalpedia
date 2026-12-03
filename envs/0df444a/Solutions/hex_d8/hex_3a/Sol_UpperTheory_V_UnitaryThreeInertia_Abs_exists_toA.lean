-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.exists_toA
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:43:50.749995+00:00
-- url     : https://prove2.me/submissions/03ba5e32-02ca-4aca-addc-3a6f1b80df95

import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs

set_option autoImplicit false
noncomputable section
open MvPowerSeries UpperTheory.V.Alg
open UpperTheory.V.UnitaryThreeInertia.Abs

theorem solution {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (W : WPres O ℤ R) {j : ℤ} {y : R} (hy : y ∈ W.part j) :
    ∃ f ∈ Fgr O W.wt j, toA W f = ⟨y, W.part_le_A hy⟩ := by
  rcases hy with ⟨f, hf, rfl⟩
  refine ⟨mkF f hf, ?_, rfl⟩
  change f ∈ (WPres.free O W.wt).part j
  rw [free_part]
  exact hf
