-- Prove2me | solution 1 for Golovanov2026ParallelSum.commutator_criterion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:11:07.591941+00:00
-- url     : https://prove2.me/submissions/944b79cc-e908-4532-94d5-703939dc12b0

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution {R : Type*} [Ring R] (na nc β τ : R) (h2 : β * (na + nc) = 1) (hτ : ∀ x : R, τ * x = x * τ) :
    (∀ X : R, (na + τ * X) * β * (nc - τ * X) =
        na * β * nc + τ * (X * (1 - β * na) - na * β * X) - τ ^ 2 * (X * β * X)) ∧
      (∀ X : R, (X * (1 - β * na) - na * β * X = X * (na * β) - na * β * X ↔
        X * (1 - β * na - na * β) = 0)) ∧
      ((∀ X : R, X * (1 - β * na) - na * β * X = X * (na * β) - na * β * X) ↔
        na * β + β * na = 1) := by
  have hβ : β * nc = 1 - β * na := by rw [← h2]; noncomm_ring
  have p2 : ∀ X : R, (X * (1 - β * na) - na * β * X = X * (na * β) - na * β * X ↔
        X * (1 - β * na - na * β) = 0) := by
    intro X
    have e : X * (1 - β * na - na * β) = X * (1 - β * na) - X * (na * β) := by noncomm_ring
    rw [e, sub_left_inj, sub_eq_zero]
  refine ⟨?_, p2, ?_⟩
  · intro X
    have e1 : na * β * (τ * X) = τ * (na * β * X) := by
      rw [hτ X, hτ (na * β * X)]; noncomm_ring
    have e2 : τ * X * β * (τ * X) = τ ^ 2 * (X * β * X) := by
      rw [show τ * X * β * (τ * X) = τ * ((X * β) * τ) * X by noncomm_ring, ← hτ (X * β)]; noncomm_ring
    have e3 : τ * X * β * nc = τ * X * (1 - β * na) := by rw [mul_assoc (τ * X), hβ]
    calc (na + τ * X) * β * (nc - τ * X)
        = na * β * nc - na * β * (τ * X) + τ * X * β * nc - τ * X * β * (τ * X) := by noncomm_ring
      _ = _ := by rw [e1, e2, e3]; noncomm_ring
  · constructor
    · intro h
      have h0 := (p2 1).1 (h 1)
      rw [one_mul] at h0
      calc na * β + β * na = 1 - (1 - β * na - na * β) := by noncomm_ring
        _ = 1 := by rw [h0, sub_zero]
    · intro h X
      apply (p2 X).2
      have h0 : 1 - β * na - na * β = 0 := by rw [← h]; noncomm_ring
      rw [h0, mul_zero]


