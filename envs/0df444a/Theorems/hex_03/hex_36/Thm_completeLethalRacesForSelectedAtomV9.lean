-- Prove2me | Theorems.hex_03.hex_36.Thm_completeLethalRacesForSelectedAtomV9
-- name    : completeLethalRacesForSelectedAtomV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:11:52.450797+00:00
-- url     : https://prove2.me/theorems/033673d9-6a69-5022-9081-1d018f2f8986
-- title:
--   The selected first lethal atom satisfies simultaneous survival and mark tests
-- statement:
--   For a simple locally finite positive-time collection supported on lethal marks, its earliest atom satisfies all survival tests simultaneously and every measurable mark-membership test equals a countable race of point counts. This yields the measurable first-atom graph for the coupled reference law.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem completeLethalRacesForSelectedAtomV9
    (S : Set (NNReal × ExcursionMarkV2)) (M : Measure (NNReal × ExcursionMarkV2))
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I) (hs : ∀ a ∈ S, a.2 ∈ I)
    (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (hh : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B))
    (F : Option (NNReal × ExcursionMarkV2)) (he : F = none ↔ S = ∅)
    (hm : ∀ a, F = some a → a ∈ S ∧ ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let L := F.elim (⊤:WithTop NNReal) (fun a => (a.1 : WithTop NNReal))
    let J := F.map Prod.snd
    (∀ t : NNReal, (t:WithTop NNReal) < L ↔ M (Ioc 0 t ×ˢ I) = 0) ∧
    (J = none ↔ L = ⊤) ∧
    (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J ∈ Option.some '' B ↔ ∃ k,
      M (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ M (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0)) := by sorry
