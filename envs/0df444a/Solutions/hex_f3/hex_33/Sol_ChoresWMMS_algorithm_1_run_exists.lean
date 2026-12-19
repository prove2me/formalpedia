-- Prove2me | solution 1 for ChoresWMMS.algorithm_1_run_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:22:26.578053+00:00
-- url     : https://prove2.me/submissions/32c7b801-40b8-49d4-9860-a59d1876fba8

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS.RunEx

open Finset

variable {n m : ℕ} [NeZero n]

theorem exists_pick (S : Finset (Fin n)) (hS : S.Nonempty) (f g : Fin n → ℝ) :
    ∃ a ∈ S, (∀ b ∈ S, f a ≤ f b) ∧ (∀ b ∈ S, f b = f a → g a ≤ g b) := by
  classical
  obtain ⟨a0, ha0, hmin0⟩ := S.exists_min_image f hS
  have hT : (S.filter (fun b => f b = f a0)).Nonempty := ⟨a0, by simp [ha0]⟩
  obtain ⟨a, haT, hmin⟩ := (S.filter (fun b => f b = f a0)).exists_min_image g hT
  simp only [mem_filter] at haT
  refine ⟨a, haT.1, fun b hb => ?_, fun b hb hfb => hmin b ?_⟩
  · rw [haT.2]; exact hmin0 b hb
  · simp only [mem_filter]; exact ⟨hb, by rw [hfb, haT.2]⟩

/-- One round of Algorithm 1: give `e` to an active agent of smallest cost, then smallest
weight; leave it unallocated if nobody is active. -/
def stepG (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n)) (e : Fin m) :
    Option (Fin n) :=
  if hS : (activeSet I own e).Nonempty then
    some (Classical.choose (exists_pick (activeSet I own e) hS (fun a => I.v a e)
      (fun a => I.w a)))
  else none

theorem bundleAfter_congr (own1 own2 : Fin m → Option (Fin n)) (t : ℕ) (a : Fin n)
    (h : ∀ e' : Fin m, e'.val < t → own1 e' = own2 e') :
    bundleAfter own1 t a = bundleAfter own2 t a := by
  ext e'
  simp only [bundleAfter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h e' (by omega)]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h e' (by omega)]; exact h2⟩

theorem stepG_congr (I : Instance (Fin n) (Fin m)) (own1 own2 : Fin m → Option (Fin n))
    (e : Fin m) (h : ∀ e' : Fin m, e'.val < e.val → own1 e' = own2 e') :
    stepG I own1 e = stepG I own2 e := by
  have hb : ∀ a, bundleAfter own1 e.val a = bundleAfter own2 e.val a :=
    fun a => bundleAfter_congr own1 own2 e.val a h
  have hA : activeSet I own1 e = activeSet I own2 e := by
    simp only [activeSet, hb]
  unfold stepG
  simp only [hA]

/-- The rounds iterated `t` times from the empty run. -/
def iter (I : Instance (Fin n) (Fin m)) : ℕ → (Fin m → Option (Fin n))
  | 0 => fun _ => none
  | t + 1 => stepG I (iter I t)

theorem iter_stable (I : Instance (Fin n) (Fin m)) :
    ∀ t, ∀ e : Fin m, e.val < t → iter I (t + 1) e = iter I t e := by
  intro t
  induction t with
  | zero => intro e he; omega
  | succ t ih =>
    intro e he
    show stepG I (iter I (t + 1)) e = stepG I (iter I t) e
    apply stepG_congr
    intro e' he'
    exact ih e' (by omega)

theorem stepG_run (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (hfix : ∀ e, own e = stepG I own e) : IsAlgorithm1Run I own := by
  intro e
  rw [hfix e]
  unfold stepG
  split_ifs with hS
  · right
    obtain ⟨hm, h1, h2⟩ := Classical.choose_spec
      (exists_pick (activeSet I own e) hS (fun a => I.v a e) (fun a => I.w a))
    exact ⟨_, hm, rfl, h1, h2⟩
  · left
    exact ⟨Finset.not_nonempty_iff_eq_empty.mp hS, rfl⟩

theorem exists_run (I : Instance (Fin n) (Fin m)) : ∃ own, IsAlgorithm1Run I own := by
  refine ⟨iter I m, stepG_run I _ (fun e => ?_)⟩
  rw [← iter_stable I m e e.isLt]
  rfl

end ChoresWMMS.RunEx

open ChoresWMMS

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) :
    ∃ own : Fin m → Option (Fin n), IsAlgorithm1Run I own :=
  ChoresWMMS.RunEx.exists_run I
