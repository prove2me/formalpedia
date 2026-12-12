-- Prove2me | Theorems.hex_46.hex_fd.Thm_ExPostPrivacy_laplace_test_mass
-- name    : ExPostPrivacy.laplace_test_mass
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:36:15.275914+00:00
-- url     : https://prove2.me/theorems/46fd90f5-0f3c-5db5-b528-076c29ef30ce
-- title:
--   Finite Laplace test marks on a fixed candidate path
-- statement:
--   The joint law of the shared Laplace path and independent comparison noises is a probability law. The index and hit flag form a measurable mark whose occurrence at a given index is determined by the clipped candidate path and the noises. Holding the candidate path fixed, each mark probability under the first input is at most exp(2D divided by the threshold scale at the mark) times its probability under the neighboring second input.
-- source:
--   Fixed-candidate comparison in Ligett et al. https://arxiv.org/pdf/1705.10829 Lemma 2.8, extended to nonincreasing scales and a miss flag.

import Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem laplace_test_mass {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (k : ℕ) (τ D : ℝ) (hD : 0 < D)
    (u : Y → X → ℝ) (hu : ∀ x, Measurable (fun y => u y x))
    (hs : ∀ y x x', adj x x' → |u y x - u y x'| ≤ D)
    (g : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath g ν) :
    let P := ν.prod (Measure.pi fun i : Fin (k+1) => PrivLearn.Generic.laplace (2 * g.t i.val))
    let mark := fun x p => ((tested k u τ x p).1, (tested k u τ x p).2.1)
    IsProbabilityMeasure P ∧ (∀ x, Measurable (mark x)) ∧
    (∀ x (i : ℕ × Bool) w v z, clip i.1 w = clip i.1 v →
      (mark x (w,z) = i ↔ mark x (v,z) = i)) ∧
    ∀ x x', adj x x' → ∀ (i : ℕ × Bool) w,
      ENNReal.ofReal (Real.exp (-(2*D / g.t i.1))) * P {z | mark x (w,z) = i} ≤
        P {z | mark x' (w,z) = i} := by sorry

end ExPostPrivacy
