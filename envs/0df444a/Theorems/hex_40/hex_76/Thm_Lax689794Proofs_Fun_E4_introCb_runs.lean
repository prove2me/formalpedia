-- Prove2me | Theorems.hex_40.hex_76.Thm_Lax689794Proofs_Fun_E4_introCb_runs
-- name    : Lax689794Proofs.Fun.E4.introCb_runs
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:27:55.561182+00:00
-- url     : https://prove2.me/theorems/4076301e-9fa4-52e5-8e69-70aa9fb5b28f
-- title:
--   Execution of one characteristic-table introduce update
-- statement:
--   The functional-machine callback for an introduce step computes the list of new characteristics associated with one well-formed input characteristic. The bound on represented values and the cost are given by the characteristic introduction cost with explicit additive constants.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E6bRun.lean#L110

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open Lax689794Proofs Lax689794Proofs.Fun
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E4
open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT
variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)
include hΔ

theorem Lax689794Proofs.Fun.E4.introCb_runs (kmax v : ℕ) (N Bs : Finset ℕ) (t : CT) (hw : t.Wf Bs kmax) (U : ℕ)
    (hU : sz t ≤ U) (hM : mx t ≤ U) (hv : v ≤ U) (hN : N.card ≤ U) (hk : kmax ≤ U)
    (hB : E3C.introCCost (U + 1) (Bs.card + kmax + 2) + 40 < B) :
    Runs Δ' B fIntroCb [toVal (kmax, v, N), toVal t] (toVal (introC kmax v N t))
      (E3C.introCCost (U + 1) (Bs.card + kmax + 2) + 30) := by sorry
