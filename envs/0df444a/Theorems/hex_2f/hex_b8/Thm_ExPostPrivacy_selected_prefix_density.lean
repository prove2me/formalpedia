-- Prove2me | Theorems.hex_2f.hex_b8.Thm_ExPostPrivacy_selected_prefix_density
-- name    : ExPostPrivacy.selected_prefix_density
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:36:14.785075+00:00
-- url     : https://prove2.me/theorems/2fb85db8-f034-5edd-812d-816fd3464a89
-- title:
--   Likelihood bound for randomized selection of a marked prefix
-- statement:
--   Given an input-dependent sequence law and independent randomization, consider disjoint measurable selection events indexed by countably many marks. Each event only sees the candidate prefix at the length specified by its mark. The reported record measurably encodes the mark and clipped prefix. Suppose that with each sequence fixed, the probability of each mark under the second input is at least its probability under the first times exp(−e) for the corresponding measurable charge. Then the partial release has mass at most one, and its reverse density is almost surely at least the reverse prefix density times exp(−e). No termination assumption is required.
-- source:
--   Common measure-theoretic step for Ligett et al. https://arxiv.org/pdf/1705.10829 Lemma 2.8 and Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 5.1.

import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem selected_prefix_density {X Y I R Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace R] [StandardBorelSpace R] [MeasurableSpace Z]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Y)) (hm : ∀ x, IsProbabilityMeasure (M x))
    (ν : Measure Z) (hn : IsProbabilityMeasure ν)
    (n : I → ℕ) (A : X → I → Set ((ℕ → Y) × Z))
    (ha : ∀ x i, MeasurableSet (A x i))
    (hd : ∀ x, Pairwise (Function.onFun Disjoint (A x)))
    (hc : ∀ x i w v z, clip (n i) w = clip (n i) v → ((w,z) ∈ A x i ↔ (v,z) ∈ A x i))
    (e : I → (ℕ → Y) → ℝ) (he : ∀ i, Measurable (e i))
    (hp : ∀ x x', adj x x' → ∀ i w,
      ENNReal.ofReal (Real.exp (-e i w)) * ν {z | (w,z) ∈ A x i} ≤ ν {z | (w,z) ∈ A x' i})
    (emit : I → (ℕ → Y) → R) (hem : ∀ i, Measurable (emit i))
    (tag : R → I) (read : R → (ℕ → Y)) (ht : Measurable tag) (hr : Measurable read)
    (h₁ : ∀ i w, tag (emit i w) = i) (h₂ : ∀ i w, read (emit i w) = w)
    (L : X → Measure R) (hl : ∀ x S, MeasurableSet S →
      L x S = ((M x).prod ν) (⋃ i, {p | emit i (clip (n i) p.1) ∈ S} ∩ A x i)) :
    (∀ x, L x Set.univ ≤ 1) ∧ ∀ x x', adj x x' → ∀ᵐ y ∂L x,
      ENNReal.ofReal (Real.exp (-e (tag y) (read y))) *
        (prefixLaw M (n (tag y)) x').rnDeriv (prefixLaw M (n (tag y)) x) (read y) ≤
          (L x').rnDeriv (L x) y := by sorry

end ExPostPrivacy
