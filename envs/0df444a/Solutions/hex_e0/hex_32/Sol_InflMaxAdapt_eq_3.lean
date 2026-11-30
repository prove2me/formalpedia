-- Prove2me | solution 1 for InflMaxAdapt.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:25.332806+00:00
-- url     : https://prove2.me/submissions/f330e56a-df6f-44a3-8e7d-098b92205a84

import Mathlib
import Theorems.hex_a4.hex_fa.Thm_InflMaxAdapt_eq_1
import Theorems.hex_fa.hex_a6.Thm_InflMaxAdapt_lemma_5

open MeasureTheory

namespace IMAE3

open InflMaxAdapt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeWeight_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (E : Finset (Sym2 V)) :
    0 ≤ edgeWeight q E := by
  unfold edgeWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => (hq e).1)
    (Finset.prod_nonneg fun e _ => by linarith [(hq e).2])

theorem sum_edgeWeight (q : Sym2 V → ℝ) : ∑ E : Finset (Sym2 V), edgeWeight q E = 1 := by
  have h := Finset.prod_add q (fun e => 1 - q e) (Finset.univ : Finset (Sym2 V))
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  unfold edgeWeight
  exact h.symm

theorem edgeProb_eq_sum (q : Sym2 V → ℝ) (ev : Finset (Sym2 V) → Prop) [DecidablePred ev] :
    edgeProb q ev = ∑ E, if ev E then edgeWeight q E else 0 := by
  unfold edgeProb
  congr
  funext E
  congr

theorem edgeProb_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : 0 ≤ edgeProb q ev := by
  unfold edgeProb
  exact Finset.sum_nonneg fun E _ => by split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_le_one (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : edgeProb q ev ≤ 1 := by
  classical
  unfold edgeProb
  calc (∑ E : Finset (Sym2 V), if ev E then edgeWeight q E else 0)
      ≤ ∑ E : Finset (Sym2 V), edgeWeight q E := by
        refine Finset.sum_le_sum fun E _ => ?_
        split_ifs <;> simp [edgeWeight_nonneg q hq]
    _ = 1 := sum_edgeWeight q

theorem edgeProb_mono (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (P Q : Finset (Sym2 V) → Prop) (h : ∀ E, P E → Q E) : edgeProb q P ≤ edgeProb q Q := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hP : P E
  · simp [hP, h E hP]
  · simp only [hP, if_false]; split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_congr (q : Sym2 V → ℝ) (P Q : Finset (Sym2 V) → Prop) (h : ∀ E, P E ↔ Q E) :
    edgeProb q P = edgeProb q Q := by
  have : P = Q := funext fun E => propext (h E)
  rw [this]

theorem edgeProb_split (q : Sym2 V → ℝ) (P Q : Finset (Sym2 V) → Prop) :
    edgeProb q P = edgeProb q (fun E => P E ∧ Q E) + edgeProb q (fun E => P E ∧ ¬ Q E) := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum, edgeProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hP : P E <;> by_cases hQ : Q E <;> simp [hP, hQ]

theorem conn_connSet_iff (E : Finset (Sym2 V)) (u v : V) (S : Finset V) :
    (Conn E u v ∧ ConnSet E v S) ↔ (Conn E u v ∧ ConnSet E u S) := by
  constructor
  · rintro ⟨h, s, hs, hvs⟩; exact ⟨h, s, hs, h.trans hvs⟩
  · rintro ⟨h, s, hs, hus⟩; exact ⟨h, s, hs, h.symm.trans hus⟩

theorem key_real (a c K : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h : a ^ 2 ≤ 8 * (a + c) * K) : max (a - c) 0 ≤ 8 * K := by
  refine max_le ?_ (by linarith)
  by_contra hne
  push Not at hne
  nlinarith [sq_nonneg (a - 8 * K)]

end IMAE3

open IMAE3 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (π : Policy V k Ω) (hπ : π.IsMeasurable) (u : V) (S : Finset V) (v : V) :
    excess q μ π u S v ≤ 8 * seedProb q μ π v * kappa q S v * kappa q S u := by
  obtain ⟨-, h1⟩ := eq_1 q hq μ π hπ u S v
  have h5 := lemma_5 q hq u v S
  have hb : edgeProb q (fun E => Conn E u v) =
      edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) +
        edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) := by
    rw [edgeProb_split q (fun E => Conn E u v) (fun E => ConnSet E u S)]
    congr 1
    exact edgeProb_congr q _ _ fun E => (conn_connSet_iff E u v S).symm
  rw [hb] at h5
  have hx : 0 ≤ seedProb q μ π v := integral_nonneg fun ω => edgeProb_nonneg q hq _
  have hkv : 0 ≤ kappa q S v := edgeProb_nonneg q hq _
  have hku : 0 ≤ kappa q S u := edgeProb_nonneg q hq _
  have key := key_real (edgeProb q (fun E => Conn E u v ∧ ConnSet E v S))
    (edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) (kappa q S v * kappa q S u) (edgeProb_nonneg q hq _)
    (edgeProb_nonneg q hq _) (mul_nonneg hkv hku) (h5.trans (le_of_eq (by ring)))
  calc excess q μ π u S v ≤ _ := h1
    _ ≤ seedProb q μ π v * (8 * (kappa q S v * kappa q S u)) :=
        mul_le_mul_of_nonneg_left key hx
    _ = 8 * seedProb q μ π v * kappa q S v * kappa q S u := by ring
