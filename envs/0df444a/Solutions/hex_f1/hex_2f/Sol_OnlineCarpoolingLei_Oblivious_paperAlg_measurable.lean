-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.paperAlg_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:43:46.202374+00:00
-- url     : https://prove2.me/submissions/755c4d95-92bb-436b-bd6d-dc1c77c60b56

import Mathlib
import Definitions.hex_c6.hex_af.Def_OnlineCarpoolingLei_Oblivious_Algorithm
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A34
theorem lawSeq_congr {n : ℕ} (E E' : ℕ → Edge n) (t : ℕ) (h : ∀ i < t, E i = E' i) :
    lawSeq E t = lawSeq E' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h t (by omega)
    simp only [lawSeq, h2]
    generalize lawSeq E t = a at h1 ⊢
    subst h1; rfl
theorem selProb_congr {n : ℕ} (E E' : ℕ → Edge n) (t : ℕ) (h : ∀ i ≤ t, E i = E' i) :
    selProb E t = selProb E' t := by
  have h1 := lawSeq_congr E E' t (fun i hi => h i hi.le)
  have h2 := h t le_rfl
  funext x
  simp only [selProb, h2]
  generalize lawSeq E t = a at h1 ⊢
  subst h1; rfl
theorem paperDisc_congr {n : ℕ} (E E' : ℕ → Edge n) (u u' : ℕ → ℝ) (t : ℕ)
    (h : ∀ i < t, E i = E' i) (hu : ∀ i < t, u i = u' i) :
    paperDisc E u t = paperDisc E' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih (fun i hi => h i (by omega)) (fun i hi => hu i (by omega))
    have h2 := selProb_congr E E' t (fun i hi => h i (by omega))
    have h3 := h t (by omega)
    have h4 := hu t (by omega)
    simp only [paperDisc, h1, h2, h3, h4]
theorem extendPrefix_apply {α : Type*} {t : ℕ} (f : ℕ → α) (i : ℕ) (hi : i < t + 1) :
    extendPrefix (fun j : Fin (t + 1) => f j.1) i = f i := by
  simp [extendPrefix, hi]
theorem signs_eq {n : ℕ} (E : ℕ → Edge n) (u : ℕ → ℝ) (t : ℕ) :
    (paperAlg n).signs E u t =
      if u t < selProb E t (fun i => (paperDisc E u t i : ℝ)) then 1 else -1 := by
  have hE : ∀ i ≤ t, extendPrefix (fun j : Fin (t + 1) => E j.1) i = E i :=
    fun i hi => extendPrefix_apply E i (by omega)
  have hu : ∀ i < t, extendPrefix (fun j : Fin (t + 1) => u j.1) i = u i :=
    fun i hi => extendPrefix_apply u i (by omega)
  have h1 := selProb_congr _ _ t hE
  have h2 := paperDisc_congr _ E _ u t (fun i hi => hE i hi.le) hu
  simp only [OnlineAlgorithm.signs, paperAlg, h1, h2, Fin.val_last, decide_eq_true_eq]
theorem disc_eq {n : ℕ} (E : ℕ → Edge n) (u : ℕ → ℝ) :
    (paperAlg n).disc E u = paperDisc E u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [OnlineAlgorithm.disc, traj] at ih ⊢
    rw [ih, signs_eq]
    rfl
theorem paperDisc_measurable {n : ℕ} (E : ℕ → Edge n) (t : ℕ) :
    Measurable (fun w : ℕ → ℝ => paperDisc E w t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hset : MeasurableSet {w : ℕ → ℝ |
        w t < selProb E t (fun i => (paperDisc E w t i : ℝ))} :=
      measurableSet_lt (measurable_pi_apply t)
        ((Measurable.of_discrete (f := fun d : Fin n → ℤ => selProb E t (fun i => (d i : ℝ)))).comp ih)
    have : (fun w : ℕ → ℝ => paperDisc E w (t + 1)) = fun w =>
        if w t < selProb E t (fun i => (paperDisc E w t i : ℝ)) then
          paperDisc E w t + (1 : ℤ) • (E t).vecZ else paperDisc E w t + (-1 : ℤ) • (E t).vecZ := by
      funext w
      simp only [paperDisc]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite hset
      ((Measurable.of_discrete (f := fun d : Fin n → ℤ => d + (1 : ℤ) • (E t).vecZ)).comp ih)
      ((Measurable.of_discrete (f := fun d : Fin n → ℤ => d + (-1 : ℤ) • (E t).vecZ)).comp ih)
theorem paperAlg_measurable' (n : ℕ) : (paperAlg n).IsMeasurable := by
  intro t E
  have hext : Measurable (fun u : Fin (t + 1) → ℝ => extendPrefix u) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i < t + 1
    · simp only [extendPrefix, hi, dite_true]; exact measurable_pi_apply _
    · simp only [extendPrefix, hi, dite_false]; exact measurable_pi_apply _
  have hd := (paperDisc_measurable (extendPrefix E) t).comp hext
  apply measurable_to_bool
  have : (paperAlg n).sign t E ⁻¹' {true} = {u | u (Fin.last t) <
      selProb (extendPrefix E) t (fun i => (paperDisc (extendPrefix E) (extendPrefix u) t i : ℝ))} := by
    ext u; simp [paperAlg]
  rw [this]
  exact measurableSet_lt (measurable_pi_apply _)
    ((Measurable.of_discrete (f := fun d : Fin n → ℤ => selProb (extendPrefix E) t
      (fun i => (d i : ℝ)))).comp hd)
end A34
theorem solution (n : ℕ) : (paperAlg n).IsMeasurable := A34.paperAlg_measurable' n
