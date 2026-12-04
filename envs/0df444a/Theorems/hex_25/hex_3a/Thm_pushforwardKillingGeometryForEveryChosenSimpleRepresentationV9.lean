-- Prove2me | Theorems.hex_25.hex_3a.Thm_pushforwardKillingGeometryForEveryChosenSimpleRepresentationV9
-- name    : pushforwardKillingGeometryForEveryChosenSimpleRepresentationV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:19:37.808947+00:00
-- url     : https://prove2.me/theorems/253a4028-352e-521d-bab7-e1f8d37767ee
-- title:
--   The pushforward coupling has exact first-lethal geometry for every represented atom set
-- statement:
--   Push the measurable first-lethal graph and the countably many finite-window evaluations onto the joint full-measure, lifetime, terminal-mark and prefix state space. Almost surely every positive-time simple point representation of the full measure then has the recorded terminal mark as its first lethal atom, with precisely the infinite-life convention when no such point exists.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_57.hex_38.Thm_measurableFirstLethalAtomGraphFromRationalRacesV9
import Theorems.hex_05.hex_63.Thm_markedKillingGraphIdentifiesFirstInfiniteExcursionV9
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem pushforwardKillingGeometryForEveryChosenSimpleRepresentationV9
    {W : Type} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (N K : W → Measure (NNReal × ExcursionMarkV2)) (L : W → WithTop NNReal)
    (J : W → Option ExcursionMarkV2) (C : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N) (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C)
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (hK : ∀ w, K w = (N w).restrict (Prod.snd ⁻¹' I))
    (hFinite : ∀ n : Nat, ∀ᵐ w ∂ R, K w (Ioc 0 (n:NNReal) ×ˢ I) ≠ ⊤)
    (D : Nat → Set ExcursionMarkV2) (hD : ∀ j, MeasurableSet (D j))
    (hSep : ∀ a b : ExcursionMarkV2, (∀ j, a ∈ D j ↔ b ∈ D j) → a = b)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hRace : ∀ᵐ w ∂ R, (∀ t : NNReal, (t : WithTop NNReal) < L w ↔ K w (Ioc 0 t ×ˢ I) = 0) ∧
      (J w = none ↔ L w = ⊤) ∧
      (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J w ∈ Option.some '' B ↔ ∃ k,
        K w (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ K w (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0))) :
    let Q := Measure.map (fun w => (N w,L w,J w,C w)) R
    ∀ᵐ z ∂Q, ∀ A : Set (NNReal × ExcursionMarkV2), (∀ a ∈ A, 0 < a.1) →
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) → z.1 = Measure.sum (fun a : A => Measure.dirac a.val) →
      if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, a.2 ∉ I
      else ∃ m : ExcursionMarkV2, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧ m ∈ I ∧
        ∀ a ∈ A, a.2 ∈ I → z.2.1 ≤ (a.1 : WithTop NNReal) := by sorry
