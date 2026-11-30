-- Prove2me | solution 1 for PvsNP.changed_responses_le_flip_budget_mul_reads
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:02:14.925851+00:00
-- url     : https://prove2.me/submissions/1601d42f-0722-4b6a-8b74-a866a7eda959

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

set_option autoImplicit false

theorem solution {Seed World Point : Type*}
    [DecidableEq World] (seeds : Finset Seed) (worlds : Finset World)
    (reads : Seed → Finset Point) (changed : Seed → World → Bool) (flipped : World → Point → Bool)
    (budget : ℕ)
    (firstHit : ∀ seed ∈ seeds, ∀ world ∈ worlds, changed seed world = true →
      ∃ point ∈ reads seed, flipped world point = true)
    (bounded : ∀ point, (worlds.filter (fun world => flipped world point = true)).card ≤ budget) :
    (∑ seed ∈ seeds, (worlds.filter (fun world => changed seed world = true)).card) ≤
      budget * ∑ seed ∈ seeds, (reads seed).card := by
  have perSeed (seed : Seed) (present : seed ∈ seeds) :
      (worlds.filter (fun world => changed seed world = true)).card ≤ budget * (reads seed).card := by
    let bad (point : Point) := worlds.filter (fun world => flipped world point = true)
    have subset : worlds.filter (fun world => changed seed world = true) ⊆ (reads seed).biUnion bad := by
      intro world member
      obtain ⟨inWorlds, different⟩ := Finset.mem_filter.mp member
      obtain ⟨point, read, flip⟩ := firstHit seed present world inWorlds different
      exact Finset.mem_biUnion.mpr ⟨point, read, Finset.mem_filter.mpr ⟨inWorlds, flip⟩⟩
    calc
      _ ≤ ((reads seed).biUnion bad).card := Finset.card_le_card subset
      _ ≤ ∑ point ∈ reads seed, (bad point).card := Finset.card_biUnion_le
      _ ≤ ∑ _point ∈ reads seed, budget := Finset.sum_le_sum (fun point _ => bounded point)
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ ∑ seed ∈ seeds, budget * (reads seed).card := Finset.sum_le_sum perSeed
    _ = _ := (Finset.mul_sum seeds (fun seed => (reads seed).card) budget).symm
