-- Prove2me | solution 1 for HurewiczSketchV2.cw_approximation_skeleton
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-19T13:41:13.055487+00:00
-- url     : https://prove2.me/submissions/3c6fa095-a996-4d32-9dfa-65be8026e044
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Contractible
import Definitions.hex_dc.hex_98.Def_HurewiczSketchV2
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Theorems.hex_6c.hex_4b.Thm_HurewiczSketchV2_cw_approximation_model

set_option autoImplicit false

/-- Every homotopy group of a one-point space is a subsingleton: every generalized
`N`-loop based at the unique point is the constant loop. -/
instance piSubsingletonPUnit (N : Type) (a : PUnit) :
    Subsingleton (HomotopyGroup N PUnit a) where
  allEq := by
    intro b c
    refine Quotient.inductionOn₂ b c ?_
    intro f g
    have hfg : f = g := Subsingleton.elim _ _
    rw [hfg]

/-- CW approximation with the `(n+1)`-skeleton carrying the low homotopy.

The CW-approximation model `Z` is supplied by the open child `cw_approximation_model`.
The skeleton `A` is realized by the one-point space, which is T2, a CW complex (discrete
topology), and has all homotopy groups trivial in every degree; hence all the `A`-clauses
are discharged by instances. -/
theorem solution
    (n : ℕ) (X : Type) [TopologicalSpace X] (x : X)
    (hconn : ∀ k : ℕ, k ≤ n + 1 → Subsingleton (HomotopyGroup.Pi k X x)) :
    ∃ (Z : TopCat) (z : Z) (A : TopCat) (a : A),
      Nonempty (Topology.CWComplex (Set.univ : Set Z)) ∧
      T2Space A ∧
      Nonempty (Topology.CWComplex (Set.univ : Set A)) ∧
      (∀ k : ℕ, k ≤ n + 1 → ∀ z' : Z, Subsingleton (HomotopyGroup.Pi k Z z')) ∧
      (∀ k : ℕ, k ≤ n + 1 → ∀ a' : A, Subsingleton (HomotopyGroup.Pi k A a')) ∧
      (∀ k : ℕ, n + 1 < k → ∀ a' : A, Subsingleton (HomotopyGroup.Pi k A a')) ∧
      Nonempty (Additive (HomotopyGroup.Pi (n + 2) Z z) ≃+
        Additive (HomotopyGroup.Pi (n + 2) X x)) ∧
      Nonempty (SP4Homology.H (n + 2) Z ≃+ SP4Homology.H (n + 2) X) := by
  obtain ⟨Z, z, hZcw, hZlow, hZpi, hZhom⟩ :=
    HurewiczSketchV2.cw_approximation_model n X x hconn
  refine ⟨Z, z, TopCat.of PUnit, PUnit.unit, hZcw, ?_, ?_, hZlow, ?_, ?_, hZpi, hZhom⟩
  · infer_instance
  · exact ⟨inferInstance⟩
  · intro k hk a'
    infer_instance
  · intro k hk a'
    infer_instance
