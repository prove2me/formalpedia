-- Prove2me | solution 1 for P05B_HistoryStepBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:07:49.389058+00:00
-- url     : https://prove2.me/submissions/11bcf8be-1be8-4529-92da-1cc4356853bd

import Definitions.hex_08.hex_76.Def_P05B_ConditionalKernelCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace P05B

open Classical

theorem tv_comm {α : Type} [Fintype α] (p q : α → ℝ) : tv p q = tv q p := by
  unfold tv
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [abs_sub_comm]

theorem tv_triangle {α : Type} [Fintype α]
    (p q r : α → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  calc
    (1 / 2 : ℝ) * ∑ a, |p a - r a|
      ≤ (1 / 2 : ℝ) * ∑ a, (|p a - q a| + |q a - r a|) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum fun a ha => abs_sub_le (p a) (q a) (r a)
        · norm_num
    _ = (1 / 2 : ℝ) * ∑ a, |p a - q a| +
        (1 / 2 : ℝ) * ∑ a, |q a - r a| := by
        rw [Finset.sum_add_distrib, mul_add]
theorem jointLaw_isPMF {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (K : α → β → ℝ)
    (hp : IsPMF p) (hK : IsKernel K) :
    IsPMF (jointLaw p K) := by
  classical
  constructor
  · rintro ⟨a, b⟩
    exact mul_nonneg (hp.1 a) (hK.1 a b)
  · unfold jointLaw
    calc
      (∑ z : α × β, p z.1 * K z.1 z.2) =
          ∑ a, ∑ b, p a * K a b := by
            rw [Fintype.sum_prod_type]
      _ = ∑ a, p a := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.mul_sum, hK.2 a]
            simp
      _ = 1 := hp.2


theorem tv_joint_same_context {α β : Type} [Fintype α] [Fintype β]
    (μ : α → ℝ) (K L : α → β → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) :
    tv (jointLaw μ K) (jointLaw μ L) = weightedKernelTV μ K L := by
  classical
  unfold tv jointLaw weightedKernelTV
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hrow : (∑ b, |μ a * K a b - μ a * L a b|) =
      μ a * ∑ b, |K a b - L a b| := by
    calc
      (∑ b, |μ a * K a b - μ a * L a b|) =
          ∑ b, μ a * |K a b - L a b| := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [← mul_sub, abs_mul, abs_of_nonneg (hμ a)]
      _ = μ a * ∑ b, |K a b - L a b| := by rw [Finset.mul_sum]
  rw [hrow]
  unfold tv
  ring

theorem tv_joint_same_kernel {α β : Type} [Fintype α] [Fintype β]
    (p q : α → ℝ) (K : α → β → ℝ) (hK : IsKernel K) :
    tv (jointLaw p K) (jointLaw q K) = tv p q := by
  classical
  unfold tv jointLaw
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hrow : (∑ b, |p a * K a b - q a * K a b|) = |p a - q a| := by
    calc
      (∑ b, |p a * K a b - q a * K a b|) =
          ∑ b, |p a - q a| * K a b := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [← sub_mul, abs_mul, abs_of_nonneg (hK.1 a b)]
      _ = |p a - q a| * ∑ b, K a b := by rw [Finset.mul_sum]
      _ = |p a - q a| := by rw [hK.2 a]; ring
  simpa using hrow

theorem weightedKernelTV_congr_zero {α β : Type} [Fintype α] [Fintype β]
    (μ : α → ℝ) (K K' L L' : α → β → ℝ)
    (hK : ∀ a, μ a = 0 ∨ K a = K' a)
    (hL : ∀ a, μ a = 0 ∨ L a = L' a) :
    weightedKernelTV μ K L = weightedKernelTV μ K' L' := by
  unfold weightedKernelTV
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hμ : μ a = 0
  · simp [hμ]
  · have hKa : K a = K' a := (hK a).resolve_left hμ
    have hLa : L a = L' a := (hL a).resolve_left hμ
    rw [hKa, hLa]

theorem context_average_eq_history_average
    {α γ β : Type} [Fintype α] [Fintype γ] [Fintype β]
    (p : α → ℝ) (C : α → γ) (K L : γ → β → ℝ) :
    weightedKernelTV (contextPush p C) K L =
      ∑ h, p h * tv (K (C h)) (L (C h)) := by
  classical
  unfold weightedKernelTV contextPush
  calc
    (∑ c, (∑ h : {h // C h = c}, p h.1) * tv (K c) (L c)) =
        ∑ c, ∑ h : {h // C h = c}, p h.1 * tv (K c) (L c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_mul]
    _ = ∑ c, ∑ h : {h // C h = c},
          p h.1 * tv (K (C h.1)) (L (C h.1)) := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro h hh
      have hch : C h.1 = c := h.2
      rw [hch]
    _ = ∑ h, p h * tv (K (C h)) (L (C h)) := by
      exact Fintype.sum_fiberwise C
        (fun h => p h * tv (K (C h)) (L (C h)))
theorem contextPush_isPMF {α γ : Type} [Fintype α] [Fintype γ]
    (p : α → ℝ) (C : α → γ) (hp : IsPMF p) :
    IsPMF (contextPush p C) := by
  classical
  constructor
  · intro c
    unfold contextPush
    exact Finset.sum_nonneg fun h hh => hp.1 h.1
  · unfold contextPush
    exact (Fintype.sum_fiberwise C p).trans hp.2

theorem historyKernelTV_split
    {α γ β : Type} [Fintype α] [Fintype γ] [Fintype β]
    (p : α → ℝ) (C : α → γ) (A : α → β → ℝ)
    (K L : γ → β → ℝ) (hp : ∀ h, 0 ≤ p h) :
    (∑ h, p h * tv (A h) (L (C h))) ≤
      (∑ h, p h * tv (A h) (K (C h))) +
        weightedKernelTV (contextPush p C) K L := by
  calc
    (∑ h, p h * tv (A h) (L (C h))) ≤
        ∑ h, p h * (tv (A h) (K (C h)) +
          tv (K (C h)) (L (C h))) := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left
        (tv_triangle (A h) (K (C h)) (L (C h))) (hp h)
    _ = (∑ h, p h * tv (A h) (K (C h))) +
        weightedKernelTV (contextPush p C) K L := by
      calc
        (∑ h, p h * (tv (A h) (K (C h)) +
            tv (K (C h)) (L (C h)))) =
            ∑ h, (p h * tv (A h) (K (C h)) +
              p h * tv (K (C h)) (L (C h))) := by
                apply Finset.sum_congr rfl
                intro h hh
                rw [mul_add]
        _ = (∑ h, p h * tv (A h) (K (C h))) +
            ∑ h, p h * tv (K (C h)) (L (C h)) := by
              rw [Finset.sum_add_distrib]
        _ = (∑ h, p h * tv (A h) (K (C h))) +
            weightedKernelTV (contextPush p C) K L := by
              rw [← context_average_eq_history_average p C K L]


theorem P05B_ConditionalKernelCorrection
    {α β : Type} [Fintype α] [Fintype β]
    (p q : α → ℝ) (K L : α → β → ℝ)
    (hp : IsPMF p) (hq : IsPMF q)
    (hK : IsKernel K) (hL : IsKernel L) :
    weightedKernelTV p K L ≤
      tv (jointLaw p K) (jointLaw q L) + tv p q := by
  calc
    weightedKernelTV p K L = tv (jointLaw p K) (jointLaw p L) :=
      (tv_joint_same_context p K L hp.1).symm
    _ ≤ tv (jointLaw p K) (jointLaw q L) +
        tv (jointLaw q L) (jointLaw p L) :=
      tv_triangle (jointLaw p K) (jointLaw q L) (jointLaw p L)
    _ = tv (jointLaw p K) (jointLaw q L) + tv p q := by
      rw [tv_joint_same_kernel q p L hL]
      rw [tv_comm (α := α) q p]

theorem P05B_HistoryStepBound
    {H γ β : Type} [Fintype H] [Fintype γ] [Fintype β]
    (p : H → ℝ) (q : γ → ℝ) (C : H → γ)
    (A : H → β → ℝ) (K L : γ → β → ℝ)
    (hp : IsPMF p) (hq : IsPMF q)
    (_hA : IsKernel A) (hK : IsKernel K) (hL : IsKernel L) :
    (∑ h, p h * tv (A h) (L (C h))) ≤
      (∑ h, p h * tv (A h) (K (C h))) +
        tv (jointLaw (contextPush p C) K) (jointLaw q L) +
          tv (contextPush p C) q := by
  have hsplit := historyKernelTV_split p C A K L hp.1
  have hsummary := P05B_ConditionalKernelCorrection
    (contextPush p C) q K L (contextPush_isPMF p C hp) hq hK hL
  calc
    (∑ h, p h * tv (A h) (L (C h))) ≤
        (∑ h, p h * tv (A h) (K (C h))) +
          weightedKernelTV (contextPush p C) K L := hsplit
    _ ≤ (∑ h, p h * tv (A h) (K (C h))) +
          (tv (jointLaw (contextPush p C) K) (jointLaw q L) +
            tv (contextPush p C) q) := by
      simpa [add_comm] using
        (add_le_add_left hsummary
          (∑ h, p h * tv (A h) (K (C h))))
    _ = (∑ h, p h * tv (A h) (K (C h))) +
          tv (jointLaw (contextPush p C) K) (jointLaw q L) +
            tv (contextPush p C) q := by ring

theorem solution
    {H γ β : Type} [Fintype H] [Fintype γ] [Fintype β]
    (p : H → ℝ) (q : γ → ℝ) (C : H → γ)
    (A : H → β → ℝ) (K L : γ → β → ℝ)
    (hp : IsPMF p) (hq : IsPMF q)
    (hA : IsKernel A) (hK : IsKernel K) (hL : IsKernel L) :
    (∑ h, p h * tv (A h) (L (C h))) ≤
      (∑ h, p h * tv (A h) (K (C h))) +
        tv (jointLaw (contextPush p C) K) (jointLaw q L) +
          tv (contextPush p C) q :=
  P05B_HistoryStepBound p q C A K L hp hq hA hK hL

end P05B

theorem solution
    {H γ β : Type} [Fintype H] [Fintype γ] [Fintype β]
    (p : H → ℝ) (q : γ → ℝ) (C : H → γ)
    (A : H → β → ℝ) (K L : γ → β → ℝ)
    (hp : P05B.IsPMF p) (hq : P05B.IsPMF q)
    (hA : P05B.IsKernel A) (hK : P05B.IsKernel K) (hL : P05B.IsKernel L) :
    (∑ h, p h * P05B.tv (A h) (L (C h))) ≤
      (∑ h, p h * P05B.tv (A h) (K (C h))) +
        P05B.tv (P05B.jointLaw (P05B.contextPush p C) K) (P05B.jointLaw q L) +
          P05B.tv (P05B.contextPush p C) q :=
  P05B.solution p q C A K L hp hq hA hK hL

#print axioms solution

#print axioms P05B.jointLaw_isPMF
#print axioms P05B.P05B_ConditionalKernelCorrection
#print axioms P05B.P05B_HistoryStepBound
#print axioms P05B.solution
