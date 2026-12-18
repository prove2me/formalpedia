-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.ncOrPrivRuleFor_weight
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:39.940518+00:00
-- url     : https://prove2.me/submissions/49e9ab80-1587-41d4-a230-9cbb9029f28f

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_95.hex_a1.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_cross_edge
import Theorems.hex_83.hex_22.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_private_hinge
import Theorems.hex_30.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_noncentralPartnerHeads_spec
import Theorems.hex_31.hex_e0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_gate_partners

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


 theorem privHingeRule_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {q : Finset V} (hpriv : IsPrivateSource lt q) :
    8 * ruleCount (privHingeRule lt hpriv) = 3 * 2 ^ Fintype.card V := by
  unfold privHingeRule
  set h := one_gate_private_exists (Classical.choose_spec hpriv.2).1 (Classical.choose_spec hpriv.2).2
  set a := Classical.choose h.2
  set b := Classical.choose (Classical.choose_spec h.2)
  set z := Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
  set x := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
  exact ruleCount_private_hinge s(z, x) hsp.2.2.2.2.2.1 hsp.2.1.symm hsp.2.2.1.symm
    hsp.2.2.2.1.symm hsp.2.2.2.2.1.symm hsp.1


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length)
    (q : { q : Finset V // q ∈ selectedSet (greedyGroups lt)[idx.1] }) :
    let g := (greedyGroups lt)[idx.1]
    (IsPrivateSource lt q.1 →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) = 3 * 2 ^ Fintype.card V) ∧
    (¬ IsPrivateSource lt q.1 → 4 ≤ g.sources.card →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) = 4 * 2 ^ Fintype.card V) ∧
    (¬ IsPrivateSource lt q.1 → g.sources.card = 2 →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) ≤ 2 * 2 ^ Fintype.card V) ∧
    (¬ IsPrivateSource lt q.1 → g.sources.card = 3 →
      8 * ruleCount (ncOrPrivRuleFor lt idx q) ≤ 3 * 2 ^ Fintype.card V) := by
  dsimp only
  have hqg : q.1 ∈ (greedyGroups lt)[idx.1].sources := selectedSet_subset _ q.2
  have hqs : q.1 ∈ singleSources lt :=
    (greedyGroups_spec lt).union_eq ▸
      mem_groupUnion_iff.mpr ⟨(greedyGroups lt)[idx.1], List.getElem_mem idx.2, hqg⟩
  have hc : (greedyGroups lt)[idx.1].center ∈ singleSides lt q.1 :=
    (greedyGroups_spec lt).center_mem_each _ (List.getElem_mem idx.2) q.1 hqg
  have hcards := central_noncentral_cards hqs hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpriv
    unfold ncOrPrivRuleFor
    rw [dif_pos hpriv]
    exact privHingeRule_weight lt hpriv
  · intro hnp hge4
    unfold ncOrPrivRuleFor
    rw [dif_neg hnp]
    simp only [hge4, ↓reduceIte]
    unfold crossGateRule
    have hmem : uniqElem hcards.2.2.2.1 ∈ triEdges q.1 :=
      sourceGates_subset_triEdges lt.O q.1
        (noncentralGateSet_subset_sourceGates hqs hc (uniqElem_mem hcards.2.2.2.1))
    exact ruleCount_cross_edge (not_isDiag_of_mem_triEdges hmem)
  · intro hnp h2
    have hnot4 : ¬ (4 ≤ (greedyGroups lt)[idx.1].sources.card) := by omega
    unfold ncOrPrivRuleFor
    rw [dif_neg hnp]
    simp only [hnot4, ↓reduceIte]
    unfold gatePartnersRule
    have ⟨hbz, hbS, hzS, hcardS⟩ := noncentralPartnerHeads_spec lt idx hqg
    have hle := ruleCount_gate_partners s(uniqElem hcards.2.1, uniqElem hcards.2.2.2.2.2)
      hbS hzS hbz
    set d : ℕ := (noncentralPartnerHeads lt idx q.1 hqg).card
    have hd_le : d ≤ 1 := by omega
    refine hle.trans (Nat.mul_le_mul_right _ ?_)
    have : d = 0 ∨ d = 1 := by omega
    rcases this with hd | hd <;> simp [hd]
  · intro hnp h3
    have hnot4 : ¬ (4 ≤ (greedyGroups lt)[idx.1].sources.card) := by omega
    unfold ncOrPrivRuleFor
    rw [dif_neg hnp]
    simp only [hnot4, ↓reduceIte]
    unfold gatePartnersRule
    have ⟨hbz, hbS, hzS, hcardS⟩ := noncentralPartnerHeads_spec lt idx hqg
    have hle := ruleCount_gate_partners s(uniqElem hcards.2.1, uniqElem hcards.2.2.2.2.2)
      hbS hzS hbz
    set d : ℕ := (noncentralPartnerHeads lt idx q.1 hqg).card
    have hd_le : d ≤ 2 := by omega
    refine hle.trans (Nat.mul_le_mul_right _ ?_)
    have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with hd | hd | hd <;> simp [hd]
