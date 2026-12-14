-- Prove2me | solution 1 for Renneson.FormalSteps.unmatched_count
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:33:30.848272+00:00
-- url     : https://prove2.me/submissions/a1f15f53-9290-4c58-970d-85e727df0766

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_2f.hex_02.Thm_Renneson_FormalSteps_count_by_center
import Theorems.hex_b7.hex_3a.Thm_Renneson_FormalSteps_degree_at

namespace Renneson

section -- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

end
end FormalExchange
end

section -- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

end
end FormalCenters
end

section -- FormalSteps.Shapes
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def finalStep (A : Finset (ZMod M)) (c : ZMod M) := ends A c \ starts A c

lemma initial_final (board : Board A) (c : ZMod M) :
    (initial A c).card = (finalStep A c).card := by
  have p := card_sdiff_add_card_inter (starts A c) (ends A c)
  have q := card_sdiff_add_card_inter (ends A c) (starts A c)
  rw [inter_comm,ends_card board] at q
  unfold initial finalStep
  omega

lemma mem_final : b ∈ finalStep A c ↔ b ∈ ends A c ∧ b ∉ starts A c := mem_sdiff
lemma mem_isolated : b ∈ isolated A c ↔ b ∈ domain A c ∧ b ∉ starts A c ∧ b ∉ ends A c := by
  rw [isolated,mem_sdiff,mem_union,not_or]

lemma ends_sub (A : Finset (ZMod M)) (c : ZMod M) : ends A c ⊆ domain A c := by
  rw [ends_eq]; exact inter_subset_left

lemma mem_atSize {r : ℕ} : b ∈ atSize A c r S ↔ (domain A c).card = r ∧ b ∈ S := by
  unfold atSize; split <;> simp_all

variable {j : ℕ}

lemma section_unmatched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) ∪ atSize A c (j+2) (finalStep A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_isolated,mem_final]
  have e : b ∈ ends A c → b ∈ domain A c := fun h => ends_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto

end
end FormalSteps
end

section -- FormalSteps.Frequencies
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

lemma unmatched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * unmatched (profile A) j =
      isolatedCount A (j+1) + pathCount A (j+2) := by
  rw [unmatched,count_by_center board size _ big,isolatedCount,pathCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_unmatched board c big]
  by_cases e : (domain A c).card = j+2
  · simp [atSize,e,initial_final board]
  · simp [atSize,e]

end
end FormalSteps
end

end Renneson

theorem solution : type_of% @Renneson.FormalSteps.unmatched_count := @Renneson.FormalSteps.unmatched_count
