-- Prove2me | Theorems.hex_42.hex_22.Thm_Lax689794Proofs_Fun_E3B_attachPlans_runs
-- name    : Lax689794Proofs.Fun.E3B.attachPlans_runs
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:03:58.53144+00:00
-- url     : https://prove2.me/theorems/4222a29c-4eca-51ac-9d99-1cad4f0ece09
-- title:
--   Execution bound for enumerating attachment plans
-- statement:
--   For a characteristic root with label set $S$, let $N\subseteq S$ be the prescribed neighbours. Under the stated node, vertex, program-table and value bounds, the attachment routine returns its functional list of plans. If $U$ is the size bound and $Q_c$ bounds the cost parameter for candidate chains, its step count is at most $$2Q_c(U+1)(2|\operatorname{allChains}(S,N)|+2).$$
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E3.lean#L1763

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
open Lax689794Proofs Lax689794Proofs.Fun
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E3B
open ToVal Lib1 Lax689794Proofs.Chars CT
variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)
include hΔ

theorem Lax689794Proofs.Fun.E3B.attachPlans_runs (U Qc v : ℕ) (N S : Finset ℕ) (y : List ℕ) (ks : List CT) (hNS : N ⊆ S)
    (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U)
    (hQc : 1000 * ((U + 1) * ((chainCands S N).length + 1)) ≤ Qc) (hB : 10 * U + 400 < B) :
    Runs Δ' B fAttachPlans [toVal v, toVal N, toVal (CT.node S y ks)] (toVal (attachPlans v N (CT.node S y ks)))
      (2 * (Qc * (U + 1) * (2 * (allChains S N).length + 2))) := by sorry
