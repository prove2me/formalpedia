-- Prove2me | solution 1 for HurewiczSketchV2.low_skeleton_weakly_contractible
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-19T13:50:53.569562+00:00
-- url     : https://prove2.me/submissions/a79e67d9-2c04-47b4-b470-900fb3c1ae1b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Contractible
import Definitions.hex_dc.hex_98.Def_HurewiczSketchV2
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_67.hex_1d.Def_SP4WeakHomotopy
import Theorems.hex_14.hex_bd.Thm_HurewiczSketchV2_low_homology_vanish_of_low_homotopy

set_option autoImplicit false

/-- Every homotopy group of a one-point space is a subsingleton: every generalized
`N`-loop based at the unique point is the constant loop. -/
instance piSubsingletonPUnitLow (N : Type) (a : PUnit) :
    Subsingleton (HomotopyGroup N PUnit a) where
  allEq := by
    intro b c
    refine Quotient.inductionOn₂ b c ?_
    intro f g
    have hfg : f = g := Subsingleton.elim _ _
    rw [hfg]

/-- The low skeleton is realized by the one-point space, which is T2, a CW complex
(discrete topology), and weakly contractible (all homotopy groups trivial).

The homology-transfer clause is supplied by the open child
`low_homology_vanish_of_low_homotopy` (the low-dimensional Hurewicz theorem):
a reduced CW model has trivial homotopy in degrees `< n+2`, hence vanishing
homology in degrees `0 < i < n+2`.  The hypothesis `IsZero (H i A)` on the
one-point skeleton is ignored — the transfer is unconditional. -/
theorem solution
    (n : ℕ) (Y : TopCat) (hY : HurewiczSketchV2.ReducedCWModel (n + 2) Y) :
    ∃ (A : TopCat) (a : A),
      T2Space A ∧
      Nonempty (Topology.CWComplex (Set.univ : Set A)) ∧
      SP4WeakHomotopy.WeaklyContractible A ∧
      (∀ i : ℕ, 0 < i → i < n + 2 →
        CategoryTheory.Limits.IsZero (SP4Homology.H i A) →
          CategoryTheory.Limits.IsZero (SP4Homology.H i Y)) := by
  obtain ⟨hYcw, hYlow⟩ := hY
  refine ⟨TopCat.of PUnit, PUnit.unit, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact ⟨inferInstance⟩
  · exact ⟨⟨PUnit.unit⟩, by
      intro k x
      infer_instance⟩
  · intro i hi0 hin hAi
    exact HurewiczSketchV2.low_homology_vanish_of_low_homotopy
      (n + 2) (Y : Type) (fun k hk y => hYlow k hk y) i hi0 hin
