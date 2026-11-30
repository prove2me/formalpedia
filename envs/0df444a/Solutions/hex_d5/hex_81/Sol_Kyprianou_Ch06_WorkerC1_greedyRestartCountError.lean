-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyRestartCountError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:08:47.275953+00:00
-- url     : https://prove2.me/submissions/49e52575-c2d1-45ed-9cd6-866e4676eb25

import Mathlib
import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal)
    (hx : ∀ i, x (i+1) = R (x i))
    (hy : ∀ i, y (i+1) = R (y i))
    (s t : NNReal) (hst : s ≤ t) (hx0 : x 0 ≤ (s : WithTop NNReal))
    (hy0 : y 0 = (s : WithTop NNReal))
    (N M : NNReal → Nat)
    (hN : ∀ (u : NNReal) (i : Nat), x i ≤ (u : WithTop NNReal) ↔ i < N u)
    (hM : ∀ (u : NNReal) (i : Nat), y i ≤ (u : WithTop NNReal) ↔ i < M u) :
    N t - N s ≤ M t ∧ M t ≤ N t - N s + 1 := by
  let k := N s
  have hk : 0 < k := (hN s 0).mp hx0
  have hkt : k ≤ N t := by
    by_contra! h
    have hh := (hN s (N t)).mpr h
    exact (lt_irrefl _) ((hN t _).mp (hh.trans (WithTop.coe_le_coe.mpr hst)))
  have hfirst : y 0 ≤ x k := by
    rw [hy0]
    apply le_of_not_ge
    intro h
    exact (lt_irrefl k) ((hN s k).mp h)
  have hsecond : x k ≤ y 1 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
    have he : j+1 = k := hj.symm
    rw [← he,hx,hy,hy0]
    exact hR ((hN s j).mpr (by change j < k; rw [← he]; exact Nat.lt_succ_self j))
  have H (i : Nat) : y i ≤ x (k+i) ∧ x (k+i) ≤ y (i+1) := by
    induction i with
    | zero => simpa using And.intro hfirst hsecond
    | succ i ih =>
      constructor
      · rw [hy i,show k+(i+1) = (k+i)+1 by omega,hx (k+i)]
        exact hR ih.1
      · rw [show k+(i+1) = (k+i)+1 by omega,hx (k+i),hy (i+1)]
        exact hR ih.2
  constructor
  · by_contra! h
    have hidx : k + M t < N t := by omega
    have hle := (H (M t)).1.trans ((hN t _).mpr hidx)
    exact (lt_irrefl _) ((hM t _).mp hle)
  · by_contra! h
    have hidx : N t - k + 1 < M t := h
    have hle := (H (N t-k)).2.trans ((hM t _).mpr hidx)
    have he : k+(N t-k) = N t := by omega
    rw [he] at hle
    exact (lt_irrefl _) ((hN t _).mp hle)
