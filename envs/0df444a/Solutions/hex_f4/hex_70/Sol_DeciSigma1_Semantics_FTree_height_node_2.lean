-- Prove2me | solution 2 for DeciSigma1.Semantics.FTree.height_node
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:39.800664+00:00
-- url     : https://prove2.me/submissions/5fd31a1a-e557-469d-b4e3-bf7281e1fb22

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_29.hex_06.Def_LeanPool_DeciSigma1_Semantics_Selector
public import Definitions.hex_b5.hex_27.Def_LeanPool_DeciSigma1_Automata_Constraints
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_36.hex_37.Def_LeanPool_DeciSigma1_Satisfiability_Decide
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics DeciSigma1.Semantics.FTree
open DeciSigma1.Constraints DeciSigma1.Constraints.PathBounds DeciSigma1.Semantics
variable {n : ℕ} {V : Type*} [Fintype V] {Γ : List (LitT n V)}
theorem solution (a : Fin n → FTree n) :
    (node a).height = (Finset.univ.sup fun i => (a i).height) + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
