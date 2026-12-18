-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.checkRules_weight_nat
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:44:53.57381+00:00
-- url     : https://prove2.me/submissions/f50d71ac-f484-4187-82fe-a87e8ab0ed6c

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_be.hex_81.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_Q_L_eq_singletonGroups
import Theorems.hex_1a.hex_cf.Thm_TuzaBelowEightThirds_TuzaEndToEnd_singletonHingeRules_weight
import Theorems.hex_d7.hex_a7.Thm_TuzaBelowEightThirds_TuzaEndToEnd_groupRules_weight

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    8 * ((checkRules lt).map ruleCount).sum +
      (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card) *
        2 ^ Fintype.card V ≤
      (8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card) *
        2 ^ Fintype.card V := by
  have hsing := singletonHingeRules_weight lt
  -- Aggregate groupRules_weight over List.finRange (greedyGroups lt).length
  let pen : PageGroup V → ℕ := fun g =>
    if g.sources.card = 1 then 0 else if g.sources.card = 3 then 12 else 10
  let bud : PageGroup V → ℕ := fun g =>
    if g.sources.card = 1 then 0 else 8 * g.sources.card
  have hflat : ∀ (L : List (Fin (greedyGroups lt).length)),
      8 * (((L.map (groupRules lt)).flatten).map ruleCount).sum +
        (L.map (fun idx => pen (greedyGroups lt)[idx.1])).sum * 2 ^ Fintype.card V ≤
        (L.map (fun idx => bud (greedyGroups lt)[idx.1])).sum * 2 ^ Fintype.card V := by
    intro L
    induction L with
    | nil => simp
    | cons idx rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.sum_cons, Nat.mul_add, Nat.add_mul]
      have h1 := groupRules_weight lt idx
      dsimp only [pen, bud] at h1 ih ⊢
      omega
  have hfin := hflat (List.finRange (greedyGroups lt).length)
  have hmap_finRange : ∀ (f : PageGroup V → ℕ),
      ((List.finRange (greedyGroups lt).length).map (fun idx => f (greedyGroups lt)[idx.1])).sum =
        ((greedyGroups lt).map f).sum := by
    intro f
    have : (List.finRange (greedyGroups lt).length).map (fun idx => f (greedyGroups lt)[idx.1]) =
        (greedyGroups lt).map f := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [this]
  rw [hmap_finRange pen, hmap_finRange bud] at hfin
  -- Compute ((greedyGroups lt).map pen).sum = 10 * M24 + 12 * M3
  have hpen_eq : ((greedyGroups lt).map pen).sum =
      10 * (size24Groups lt).length + 12 * (size3Groups lt).length := by
    have haux : ∀ (L : List (PageGroup V)),
        (∀ g ∈ L, 1 ≤ g.sources.card) →
        (L.map pen).sum =
          10 * (L.filter (fun g => decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card))).length +
          12 * (L.filter (fun g => decide (g.sources.card = 3))).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons g rest ih =>
        have hpos := hL g (List.mem_cons_self ..)
        have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem g hx))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hcases : g.sources.card = 1 ∨ g.sources.card = 2 ∨
            g.sources.card = 3 ∨ 4 ≤ g.sources.card := by omega
        rcases hcases with h1 | h2 | h3 | h4
        · have hp : pen g = 0 := by simp [pen, h1]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = false := by simp; omega
          have hd2 : decide (g.sources.card = 3) = false := by simp; omega
          simp only [hp, hd1, hd2, Bool.false_eq_true, ↓reduceIte, zero_add, ih']
        · have hp : pen g = 10 := by simp [pen, h2]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = true := by simp; omega
          have hd2 : decide (g.sources.card = 3) = false := by simp; omega
          simp only [hp, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih']; omega
        · have hp : pen g = 12 := by simp [pen, h3]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = false := by simp; omega
          have hd2 : decide (g.sources.card = 3) = true := by simp; omega
          simp only [hp, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih']; omega
        · have hp : pen g = 10 := by
            have hn1 : ¬ (g.sources.card = 1) := by omega
            have hn3 : ¬ (g.sources.card = 3) := by omega
            simp [pen, hn1, hn3]
          have hd1 : decide (g.sources.card = 2 ∨ 4 ≤ g.sources.card) = true := by simp; omega
          have hd2 : decide (g.sources.card = 3) = false := by simp; omega
          simp only [hp, hd1, hd2, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih']; omega
    exact haux (greedyGroups lt) (fun g hg => Finset.card_pos.mpr ((greedyGroups_spec lt).nonempty_each g hg))
  -- Compute ((greedyGroups lt).map bud).sum + 8 * (Q_L lt).card = 8 * (singleSources lt).card
  have hbud_eq : ((greedyGroups lt).map bud).sum + 8 * (Q_L lt).card =
      8 * (singleSources lt).card := by
    have haux : ∀ (L : List (PageGroup V)),
        (L.map bud).sum + 8 * ((L.filter (fun g => decide (g.sources.card = 1))).length) =
          8 * (L.map (fun g => g.sources.card)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons g rest ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases h1 : g.sources.card = 1
        · have hb : bud g = 0 := by simp [bud, h1]
          have hd : decide (g.sources.card = 1) = true := by simp [h1]
          simp only [hb, hd, ↓reduceIte, List.length_cons]; omega
        · have hb : bud g = 8 * g.sources.card := by simp [bud, h1]
          have hd : decide (g.sources.card = 1) = false := by simp [h1]
          simp only [hb, hd, Bool.false_eq_true, ↓reduceIte]; omega
    have h := haux (greedyGroups lt)
    change ((greedyGroups lt).map bud).sum + 8 * (singletonGroups lt).length =
      8 * ((greedyGroups lt).map (fun g => g.sources.card)).sum at h
    rw [greedyGroups_sum_card lt, ← card_Q_L_eq_singletonGroups lt] at h
    exact h
  rw [hpen_eq] at hfin
  rw [checkRules, List.map_append, List.sum_append, Nat.mul_add]
  have hmul : (10 * (size24Groups lt).length + 12 * (size3Groups lt).length + 8 * (Q_L lt).card) *
      2 ^ Fintype.card V =
      (10 * (size24Groups lt).length + 12 * (size3Groups lt).length) * 2 ^ Fintype.card V +
      (8 * (Q_L lt).card) * 2 ^ Fintype.card V := by ring
  have hmul2 : (8 * (singleSources lt).card + (Q_L_priv lt).card + 2 * (H_L lt).card) *
      2 ^ Fintype.card V =
      ((greedyGroups lt).map bud).sum * 2 ^ Fintype.card V +
      (8 * (Q_L lt).card) * 2 ^ Fintype.card V +
      ((Q_L_priv lt).card + 2 * (H_L lt).card) * 2 ^ Fintype.card V := by
    rw [← hbud_eq]; ring
  rw [hmul, hmul2]
  omega
