-- Prove2me | solution 1 for HypercliqueRefutation.FourClique.observation_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:20.484858+00:00
-- url     : https://prove2.me/submissions/6c714a97-5a39-4915-8725-902b5357535f

import Mathlib
import Definitions.hex_b9.hex_83.Def_HypercliqueRefutation_FourClique_WeightedProducts

set_option autoImplicit false
set_option maxHeartbeats 0

open HypercliqueRefutation.FourClique

private theorem p2m_reorder_nine {K : Type*} [AddCommMonoid K]
    {N : Type*} [Fintype N] {A : Type*} [Fintype A] {B : Type*} [Fintype B] {L : Type*} [Fintype L]
    (f : N → N → L → N → A → B → N → A → B → K) :
    ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ a : A, ∑ b : B, ∑ u : N, ∑ c : A, ∑ d : B, f x y l z a b u c d =
      ∑ a : A, ∑ c : A, ∑ b : B, ∑ d : B, ∑ l : L, ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
  classical
  calc
    ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ a : A, ∑ b : B, ∑ u : N, ∑ c : A, ∑ d : B, f x y l z a b u c d =
        ∑ x : N, ∑ y : N, ∑ l : L, ∑ a : A, ∑ z : N, ∑ b : B, ∑ u : N, ∑ c : A, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ =
        ∑ x : N, ∑ y : N, ∑ a : A, ∑ l : L, ∑ z : N, ∑ b : B, ∑ u : N, ∑ c : A, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ =
        ∑ x : N, ∑ a : A, ∑ y : N, ∑ l : L, ∑ z : N, ∑ b : B, ∑ u : N, ∑ c : A, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ b : B, ∑ u : N, ∑ c : A, ∑ d : B, f x y l z a b u c d := by
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ b : B, ∑ c : A, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ c : A, ∑ b : B, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ l : L, ∑ c : A, ∑ z : N, ∑ b : B, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ c : A, ∑ l : L, ∑ z : N, ∑ b : B, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ c : A, ∑ y : N, ∑ l : L, ∑ z : N, ∑ b : B, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ b : B, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ x : N, ∑ y : N, ∑ l : L, ∑ b : B, ∑ z : N, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ x : N, ∑ y : N, ∑ b : B, ∑ l : L, ∑ z : N, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ x : N, ∑ b : B, ∑ y : N, ∑ l : L, ∑ z : N, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ u : N, ∑ d : B, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ d : B, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ x : N, ∑ y : N, ∑ l : L, ∑ d : B, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ x : N, ∑ y : N, ∑ d : B, ∑ l : L, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ x : N, ∑ d : B, ∑ y : N, ∑ l : L, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ d : B, ∑ x : N, ∑ y : N, ∑ l : L, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ d : B, ∑ x : N, ∑ l : L, ∑ y : N, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ c : A, ∑ b : B, ∑ d : B, ∑ l : L, ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, f x y l z a b u c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm

private theorem p2m_reorder_six {K : Type*} [AddCommMonoid K]
    {N : Type*} [Fintype N] {A : Type*} [Fintype A] {B : Type*} [Fintype B]
    (f : N → N → N → N → A → B → K) :
    ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, ∑ a : A, ∑ b : B, f x y z u a b =
      ∑ a : A, ∑ b : B, ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, f x y z u a b := by
  classical
  calc
    ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, ∑ a : A, ∑ b : B, f x y z u a b =
        ∑ x : N, ∑ y : N, ∑ z : N, ∑ a : A, ∑ u : N, ∑ b : B, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ =
        ∑ x : N, ∑ y : N, ∑ a : A, ∑ z : N, ∑ u : N, ∑ b : B, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ =
        ∑ x : N, ∑ a : A, ∑ y : N, ∑ z : N, ∑ u : N, ∑ b : B, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, ∑ b : B, f x y z u a b := by
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ z : N, ∑ b : B, ∑ u : N, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ y : N, ∑ b : B, ∑ z : N, ∑ u : N, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ x : N, ∑ b : B, ∑ y : N, ∑ z : N, ∑ u : N, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ a : A, ∑ b : B, ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, f x y z u a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

private theorem p2m_reverse_four {K : Type*} [AddCommMonoid K]
    {N : Type*} [Fintype N]
    (f : N → N → N → N → K) :
    ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, f x y z u =
      ∑ z : N, ∑ u : N, ∑ x : N, ∑ y : N, f x y z u := by
  classical
  calc
    ∑ x : N, ∑ y : N, ∑ z : N, ∑ u : N, f x y z u =
        ∑ x : N, ∑ z : N, ∑ y : N, ∑ u : N, f x y z u := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ z : N, ∑ x : N, ∑ y : N, ∑ u : N, f x y z u := by
      exact Finset.sum_comm
    _ =
        ∑ z : N, ∑ x : N, ∑ u : N, ∑ y : N, f x y z u := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ =
        ∑ z : N, ∑ u : N, ∑ x : N, ∑ y : N, f x y z u := by
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm

private theorem p2m_expand_six {K : Type*} [CommSemiring K]
    {N A B : Type*} [Fintype N] [Fintype A] [Fintype B]
    (w : K) (p q : N → A → B → K) :
    w * (∑ z, ∑ a, ∑ b, p z a b) * (∑ u, ∑ c, ∑ d, q u c d) =
      ∑ z, ∑ a, ∑ b, ∑ u, ∑ c, ∑ d, w * p z a b * q u c d := by
  rw [mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, mul_assoc]

private theorem p2m_mean_self {K : Type*} [Field K] [CharZero K] (s : K) :
    (1 / 2 : K) * (s + s) = s := by
  ring

theorem solution {K : Type*} [Field K] [CharZero K]
    {n nA nB L : ℕ}
    (h : Fin L → Fin nA → Fin nB → K) (w : Fin L → K)
    (hw : CancellationIdentity h w)
    (A : Fin nA → Matrix (Fin n) (Fin n) K)
    (B : Fin nB → Matrix (Fin n) (Fin n) K)
    (hA : ∀ a, (A a).IsSymm) (hB : ∀ b, (B b).IsSymm) :
    alternatingContraction A B = weightedTrace h w A B := by
  classical
  let T : Fin nA → Fin nA → Fin nB → Fin nB → K := fun a c b d =>
    ∑ x, ∑ y, ∑ z, ∑ u, A a x z * B b z y * A c y u * B d u x
  let C : Fin nA → Fin nA → Fin nB → Fin nB → K := fun a c b d =>
    ∑ l, w l * (h l a b * h l c d)
  let S : K := ∑ a, ∑ c, ∑ b, ∑ d, C a c b d * T a c b d
  have hT (a c : Fin nA) (b d : Fin nB) : T a c b d = T a c d b := by
    dsimp only [T]
    rw [p2m_reverse_four]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro u _
    rw [(hA a).apply x z, (hA c).apply y u,
      (hB b).apply u x, (hB d).apply z y]
    ring
  have hcoef (a c : Fin nA) (b d : Fin nB) :
      (1 / 2 : K) * (C a c b d + C a c d b) =
        (if a = c then 1 else 0) * (if b = d then 1 else 0) := by
    simpa only [C, mul_add, Finset.sum_add_distrib] using hw a c b d
  have hweighted : weightedTrace h w A B = S := by
    unfold weightedTrace weightedProduct
    simp_rw [p2m_expand_six]
    calc
      (∑ x, ∑ y, ∑ l, ∑ z, ∑ a, ∑ b, ∑ u, ∑ c, ∑ d,
        w l * (h l a b * A a x z * B b z y) *
          (h l c d * A c y u * B d u x)) =
          ∑ x, ∑ y, ∑ l, ∑ z, ∑ a, ∑ b, ∑ u, ∑ c, ∑ d,
            w l * (h l a b * h l c d) *
              (A a x z * B b z y * A c y u * B d u x) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = ∑ a, ∑ c, ∑ b, ∑ d, ∑ l, ∑ x, ∑ y, ∑ z, ∑ u,
          w l * (h l a b * h l c d) *
            (A a x z * B b z y * A c y u * B d u x) :=
        p2m_reorder_nine (fun x y l z a b u c d =>
          w l * (h l a b * h l c d) *
            (A a x z * B b z y * A c y u * B d u x))
      _ = S := by
        dsimp only [S, C, T]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
  have halt : alternatingContraction A B = ∑ a, ∑ b, T a a b b := by
    dsimp only [alternatingContraction, T]
    exact p2m_reorder_six (fun x y z u a b =>
      A a x z * B b z y * A a y u * B b u x)
  have hswap : (∑ a, ∑ c, ∑ b, ∑ d, C a c d b * T a c b d) = S := by
    dsimp only [S]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    exact congrArg (fun t => C a c b d * t) (hT a c d b)
  have hsplit :
      (∑ a, ∑ c, ∑ b, ∑ d,
        (1 / 2 : K) * (C a c b d + C a c d b) * T a c b d) =
      (1 / 2 : K) * (S + (∑ a, ∑ c, ∑ b, ∑ d, C a c d b * T a c b d)) := by
    dsimp only [S]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hcollapse :
      (∑ a, ∑ c, ∑ b, ∑ d,
        (1 / 2 : K) * (C a c b d + C a c d b) * T a c b d) =
      ∑ a, ∑ b, T a a b b := by
    simp_rw [hcoef]
    simp [ite_mul, mul_ite]
  rw [hswap, p2m_mean_self] at hsplit
  exact halt.trans (hcollapse.symm.trans (hsplit.trans hweighted.symm))
