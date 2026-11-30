-- Prove2me | solution 1 for RSGPaper.thm_5_2_fourth_root_reduction
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:23:11.083058+00:00
-- url     : https://prove2.me/submissions/7bfe3896-e439-45bb-9ca0-00ca75a6a90b

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_c8.hex_47.Thm_RSGPaper_QuarticNumericFinish_joint
import Theorems.hex_37.hex_ba.Thm_RSGPaper_QuarticSplitOutput_split_joint
import Mathlib
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Group.Subgroup.Map

section

set_option autoImplicit false
set_option maxHeartbeats 2350000

namespace RSGPaper.QuarticNumericFinish

open RSGRecognition
open QuarticSATWidth
open QuarticNumericMachineAgreement

theorem split_proved :
    ∃ (C : ℕ) (M₁ M₂ : Turing.TM2ComputableAux Bool Bool) (reduce supply : Word → Word),
      ∀ φ : Formula,
        let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          (((formulaWord φ).length : ℝ) + 1) ^ C
        RunsWithin id M₁ reduce (formulaWord φ) T ∧
        RunsWithin id M₂ supply (formulaWord φ) T ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
          (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
          reduce (formulaWord φ) = graphWord G adj ∧
          supply (formulaWord φ) = chartWord ch ++ permsWord gens ∧
          (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
          G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
          (IsRSG G ↔ Satisfiable φ) ∧
          NoNontrivialModule G ∧
          IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
          HasSystem G IndexKind.vertex ∧ HasSystem G IndexKind.edge ∧
          (∀ g ∈ GraphAut G, InChart ch g) ∧
          Subgroup.closure {g | g ∈ gens} = GraphAut G :=
  QuarticSplitOutput.split_joint joint


end RSGPaper.QuarticNumericFinish

end

set_option autoImplicit false
open RSGRecognition RSGPaper
theorem solution :
    ∃ (C : ℕ) (M₁ M₂ : Turing.TM2ComputableAux Bool Bool) (reduce supply : Word → Word),
      ∀ φ : Formula,
        let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          (((formulaWord φ).length : ℝ) + 1) ^ C
        RunsWithin id M₁ reduce (formulaWord φ) T ∧
        RunsWithin id M₂ supply (formulaWord φ) T ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
          (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
          reduce (formulaWord φ) = graphWord G adj ∧
          supply (formulaWord φ) = chartWord ch ++ permsWord gens ∧
          (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
          G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
          (IsRSG G ↔ Satisfiable φ) ∧
          NoNontrivialModule G ∧
          IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
          HasSystem G IndexKind.vertex ∧ HasSystem G IndexKind.edge ∧
          (∀ g ∈ GraphAut G, InChart ch g) ∧
          Subgroup.closure {g | g ∈ gens} = GraphAut G := by
  exact RSGPaper.QuarticNumericFinish.split_proved
#print axioms solution
