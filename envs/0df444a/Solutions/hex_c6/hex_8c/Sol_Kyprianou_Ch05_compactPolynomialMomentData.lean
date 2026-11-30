-- Prove2me | solution 1 for Kyprianou.Ch05.compactPolynomialMomentData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:59:27.754415+00:00
-- url     : https://prove2.me/submissions/f95d279d-e396-4751-815f-0a295ad980b1

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem solution {I : Type} (l : Filter I)
    (N : I → Measure Real) (R : Measure Real)
    (hi : ∀ (i : I) (n : Nat), Integrable (fun z : Real => z^n) (N i))
    (hiR : ∀ n : Nat, Integrable (fun z : Real => z^n) R)
    (hmom : ∀ n : Nat, Tendsto (fun i => ∫ z : Real, z^n ∂(N i)) l
      (nhds (∫ z : Real, z^n ∂ R)))
    (p : Polynomial Real) :
    (∀ i, Integrable (fun z => p.eval z) (N i)) ∧
    Integrable (fun z => p.eval z) R ∧
    Tendsto (fun i => ∫ z, p.eval z ∂(N i)) l
      (nhds (∫ z, p.eval z ∂ R)) := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    refine ⟨fun i => (hi i n).const_mul a, (hiR n).const_mul a, ?_⟩
    simpa only [integral_const_mul] using (hmom n).const_mul a
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    refine ⟨fun i => (hp.1 i).add (hq.1 i), hp.2.1.add hq.2.1, ?_⟩
    have hh := hp.2.2.add hq.2.2
    rw [← integral_add hp.2.1 hq.2.1] at hh
    apply hh.congr'
    filter_upwards [] with i
    exact (integral_add (hp.1 i) (hq.1 i)).symm
