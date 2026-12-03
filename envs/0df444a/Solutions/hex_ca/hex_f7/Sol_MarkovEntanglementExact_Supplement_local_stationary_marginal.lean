-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.local_stationary_marginal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:21:13.945143+00:00
-- url     : https://prove2.me/submissions/25a93b11-9404-4a77-b381-7b0d315a9662

import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_23.hex_f9.Def_MarkovEntanglementExact_IsOccupancy

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators
open MarkovEntanglement
open MarkovEntanglementExact

theorem solution
    {XA XB : Type*} [Fintype XA] [Fintype XB] [DecidableEq XA] [DecidableEq XB]
    (P : Matrix (XA × XB) (XA × XB) ℝ) (hP : IsTransitionMatrix P)
    (μ : XA × XB → ℝ) (hμ : IsOccupancy μ) (hstat : IsStationary P μ)
    (PπA : Matrix XA XA ℝ) (PπB : Matrix XB XB ℝ)
    (hPπA : IsLocalTransitionA P μ PπA) (hPπB : IsLocalTransitionB P μ PπB) :
    IsStationary PπA (marginalA μ) ∧ IsStationary PπB (marginalB μ) := by
  constructor
  · intro a'
    calc
      (∑ a : XA, marginalA μ a * PπA a a') =
          ∑ a : XA, ∑ b : XB, μ (a, b) * (∑ b' : XB, P (a, b) (a', b')) :=
        Finset.sum_congr rfl (fun a _ => hPπA a a')
      _ = ∑ p : XA × XB, μ p * (∑ b' : XB, P p (a', b')) :=
        (Fintype.sum_prod_type (fun p : XA × XB =>
          μ p * (∑ b' : XB, P p (a', b')))).symm
      _ = ∑ b' : XB, ∑ p : XA × XB, μ p * P p (a', b') := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ b' : XB, μ (a', b') :=
        Finset.sum_congr rfl (fun b' _ => hstat (a', b'))
      _ = marginalA μ a' := rfl
  · intro b'
    calc
      (∑ b : XB, marginalB μ b * PπB b b') =
          ∑ b : XB, ∑ a : XA, μ (a, b) * (∑ a' : XA, P (a, b) (a', b')) :=
        Finset.sum_congr rfl (fun b _ => hPπB b b')
      _ = ∑ a : XA, ∑ b : XB, μ (a, b) * (∑ a' : XA, P (a, b) (a', b')) :=
        Finset.sum_comm
      _ = ∑ p : XA × XB, μ p * (∑ a' : XA, P p (a', b')) :=
        (Fintype.sum_prod_type (fun p : XA × XB =>
          μ p * (∑ a' : XA, P p (a', b')))).symm
      _ = ∑ a' : XA, ∑ p : XA × XB, μ p * P p (a', b') := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ a' : XA, μ (a', b') :=
        Finset.sum_congr rfl (fun a' _ => hstat (a', b'))
      _ = marginalB μ b' := rfl

#print axioms solution
