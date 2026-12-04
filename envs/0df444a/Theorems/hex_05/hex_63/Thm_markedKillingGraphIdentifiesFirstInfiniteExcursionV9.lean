-- Prove2me | Theorems.hex_05.hex_63.Thm_markedKillingGraphIdentifiesFirstInfiniteExcursionV9
-- name    : markedKillingGraphIdentifiesFirstInfiniteExcursionV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:18.447929+00:00
-- url     : https://prove2.me/theorems/05633c28-20ae-519d-bd91-24e87445d57d
-- title:
--   A measurable killing graph selects the actual first lethal excursion
-- statement:
--   For a simple atomic measure with locally finite lethal marks, the lifetime and mark determined by the countable measurable killing graph are precisely its earliest lethal atom. If no such atom exists, the lifetime is infinite and the mark is absent.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem markedKillingGraphIdentifiesFirstInfiniteExcursionV9
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (N : Measure (NNReal × ExcursionMarkV2)) (A : Set (NNReal × ExcursionMarkV2))
    (hp : ∀ p ∈ A, 0 < p.1)
    (hi : ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b)
    (hf : ∀ t : NNReal, {a ∈ A | a.2 ∈ I ∧ a.1 ≤ t}.Finite)
    (hN : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (l : WithTop NNReal) (J : Option ExcursionMarkV2)
    (hT : ∀ k, (v k : WithTop NNReal) < l ↔ N (Ioc 0 (v k) ×ˢ I) = 0)
    (hJ : J = none ↔ l = ⊤)
    (hR : ∀ j, J ∈ Option.some '' D j ↔ ∃ k, N (Ioc 0 (v k) ×ˢ (I ∩ D j)) ≠ 0 ∧
          N (Ioc 0 (v k) ×ˢ (I ∩ (D j)ᶜ)) = 0) :
    if l = ⊤ then J = none ∧ ∀ a ∈ A, a.2 ∉ I
    else ∃ m : ExcursionMarkV2, J = some m ∧ (l.untopD 0,m) ∈ A ∧ m ∈ I ∧
      ∀ a ∈ A, a.2 ∈ I → l ≤ (a.1 : WithTop NNReal) := by sorry
