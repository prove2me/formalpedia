-- Prove2me | solution 1 for AstromPOMDP.Bounds.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:41:48.234079+00:00
-- url     : https://prove2.me/submissions/6fb66538-e934-4bbd-82e5-ad75cb3511a2

import Definitions.hex_5f.hex_91.Def_AstromPOMDP_Bounds_Model
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Ring
open AstromPOMDP.Bounds
set_option autoImplicit false

variable {St Obs : Type*} [Fintype St] [Fintype Obs] {d N : ℕ}

private theorem completeLe (m : Model St Obs d N) (n : ℕ) (i : St) (u : m.U) :
    completeStages m (n+1) i ≤ completeRHS m (N-n) (completeStages m n) i u.val := by
  have hc : ContinuousOn (completeRHS m (N-n) (completeStages m n) i) m.U := by
    unfold completeRHS
    apply (m.g_cont _ _).add
    apply continuousOn_finsetSum
    intro j _
    exact (m.P_cont _ _ _).mul continuousOn_const
  rw [completeStages]
  apply ciInf_le
  obtain ⟨c,hc⟩ := m.U_compact.bddBelow_image hc
  refine ⟨c, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact hc ⟨v.val, v.property, rfl⟩

private theorem observationSum (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (i : St) : ∑ j, z m t u w j i = predict m t u w i := by
  unfold z predict
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, m.q_sum, one_mul, mul_comm]

private theorem postScale (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (j : Obs) (i : St) :
    l1 (z m t u w j) * posterior m t u w j i = z m t u w j i := by
  unfold posterior
  by_cases h : l1 (z m t u w j) = 0
  · have hi : |z m t u w j i| ≤ l1 (z m t u w j) :=
      Finset.single_le_sum (f := fun k => |z m t u w j k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [h] at hi
    rw [h, zero_mul, abs_nonpos_iff.mp hi]
  · exact mul_div_cancel₀ _ h

private theorem average (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (L : St → ℝ) :
    ∑ j, l1 (z m t u w j) * (∑ i, L i * posterior m t u w j i) =
    ∑ i, L i * predict m t u w i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← observationSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, postScale]

private theorem completeAverage (m : Model St Obs d N) (t : ℕ) (u : Control d)
    (w : Belief St) (L : St → ℝ) :
    ∑ i, completeRHS m t L i u * w i =
      (∑ i, m.g u i t * w i) + ∑ i, L i * predict m t u w i := by
  simp only [completeRHS, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [predict, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

private theorem postPos (m : Model St Obs d N) (t : ℕ) (u : m.U)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) (j : Obs) (i : St) :
    0 ≤ posterior m t u.val w j i := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => mul_nonneg
      (mul_nonneg (m.q_nonneg i j) (m.P_nonneg _ u.property _ s i)) (hw s))
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem lowerStep (m : Model St Obs d N) (n : ℕ)
    (ih : ∀ w : Belief St, (∀ i, 0 ≤ w i) →
      ∑ i, completeStages m n i * w i ≤ beliefStages m n w)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) (u : m.U) :
    ∑ i, completeStages m (n+1) i * w i ≤
      bellmanRHS m (N-n) (beliefStages m n) w u.val := by
  apply le_trans (b := ∑ i, completeRHS m (N-n) (completeStages m n) i u.val * w i)
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (completeLe m n i u) (hw i))
  rw [completeAverage, ← average]
  unfold bellmanRHS
  apply add_le_add le_rfl
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (ih _ (postPos m (N-n) u w hw j)) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

private theorem lower (m : Model St Obs d N) (n : ℕ)
    (w : Belief St) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, completeStages m n i * w i ≤ beliefStages m n w := by
  induction n generalizing w with
  | zero => simp [completeStages, beliefStages]
  | succ n ih =>
    have : Nonempty m.U := m.U_nonempty.to_subtype
    rw [beliefStages]
    exact le_ciInf (lowerStep m n ih w hw)

theorem solution {St Obs : Type*} [Fintype St] [DecidableEq St] [Nonempty St]
    [Fintype Obs] [DecidableEq Obs] [Nonempty Obs]
    {d N : ℕ} [NeZero N] (m : Model St Obs d N) :
    ∀ t, 1 ≤ t → t ≤ N → ∀ w, IsBelief w → Vprime m t w ≤ V m t w := by
  exact fun t _ _ w hw => lower m (N + 1 - t) w hw.1
