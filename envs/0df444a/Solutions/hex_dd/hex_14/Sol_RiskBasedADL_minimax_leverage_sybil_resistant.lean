-- Prove2me | solution 1 for RiskBasedADL.minimax_leverage_sybil_resistant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:14:59.719999+00:00
-- url     : https://prove2.me/submissions/5244f16c-e229-41cc-9d30-fa1f429f0ade

import Mathlib
import Definitions.hex_42.hex_49.Def_RiskBasedADL_WaterFilling

namespace RBADL_SYBIL

open RiskBasedADL

variable {ι : Type*} [Fintype ι]

lemma demand_continuous (pτ : ℝ) (q E : ι → ℝ) : Continuous (wfDemand pτ q E) := by
  unfold wfDemand
  fun_prop

lemma demand_zero (pτ : ℝ) (q E : ι → ℝ) (hq : ∀ i, 0 ≤ q i) :
    wfDemand pτ q E 0 = ∑ i, q i := by
  unfold wfDemand
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [hq i]

lemma demand_large (pτ : ℝ) (hpτ : 0 < pτ) (q E : ι → ℝ) (hE : ∀ i, 0 < E i) :
    wfDemand pτ q E (∑ i, pτ * |q i| / E i) = 0 := by
  unfold wfDemand
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hle : pτ * |q i| / E i ≤ ∑ j, pτ * |q j| / E j :=
    Finset.single_le_sum (f := fun j => pτ * |q j| / E j)
      (fun j _ => by have := hE j; positivity) (Finset.mem_univ i)
  have hEi := hE i
  have h1 : E i / pτ * (pτ * |q i| / E i) = |q i| := by field_simp
  have h2 : E i / pτ * (pτ * |q i| / E i) ≤ E i / pτ * ∑ j, pτ * |q j| / E j :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have h3 : q i ≤ |q i| := le_abs_self _
  apply max_eq_right
  linarith

lemma thr_set_nonempty (pτ : ℝ) (hpτ : 0 < pτ) (q E : ι → ℝ) (hE : ∀ i, 0 < E i)
    (Q : ℝ) (hQ : 0 ≤ Q) : ({t : ℝ | 0 ≤ t ∧ wfDemand pτ q E t ≤ Q}).Nonempty := by
  refine ⟨∑ i, pτ * |q i| / E i, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun j _ => by have := hE j; positivity)
  · rw [demand_large pτ hpτ q E hE]; exact hQ

lemma thr_set_bdd (pτ : ℝ) (q E : ι → ℝ) (Q : ℝ) :
    BddBelow ({t : ℝ | 0 ≤ t ∧ wfDemand pτ q E t ≤ Q}) := ⟨0, fun _ h => h.1⟩

lemma demand_thr (pτ : ℝ) (hpτ : 0 < pτ) (q E : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hE : ∀ i, 0 < E i) (Q : ℝ) (hQ : 0 ≤ Q) (hQ' : Q < ∑ i, q i) :
    wfDemand pτ q E (wfThreshold pτ q E Q) = Q := by
  set S := {t : ℝ | 0 ≤ t ∧ wfDemand pτ q E t ≤ Q} with hS
  have hne := thr_set_nonempty pτ hpτ q E hE Q hQ
  have hbdd := thr_set_bdd pτ q E Q
  have hcl : IsClosed S := by
    have : S = Set.Ici 0 ∩ (wfDemand pτ q E) ⁻¹' Set.Iic Q := by
      ext t; simp [hS]
    rw [this]
    exact isClosed_Ici.inter (isClosed_Iic.preimage (demand_continuous pτ q E))
  have hmem : wfThreshold pτ q E Q ∈ S := hcl.csInf_mem hne hbdd
  rcases lt_or_eq_of_le hmem.2 with hlt | heq
  · exfalso
    set t := wfThreshold pτ q E Q with ht
    have hpos : 0 < t := by
      rcases lt_or_eq_of_le hmem.1 with h | h
      · exact h
      · exfalso
        have := hmem.2
        rw [← h, demand_zero pτ q E hq] at this
        linarith
    have hev : ∀ᶠ y in nhds t, wfDemand pτ q E y < Q :=
      ((demand_continuous pτ q E).tendsto t).eventually (gt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set y := t - min ε t / 2 with hy
    have hmin : 0 < min ε t := lt_min hε hpos
    have hmin2 : min ε t ≤ t := min_le_right _ _
    have hmin3 : min ε t ≤ ε := min_le_left _ _
    have hyS : y ∈ S := by
      refine ⟨by rw [hy]; linarith, le_of_lt (hball ?_)⟩
      rw [Real.dist_eq, hy, abs_lt]; constructor <;> linarith
    have : t ≤ y := csInf_le hbdd hyS
    rw [hy] at this; linarith
  · exact heq

lemma thr_nonneg (pτ : ℝ) (q E : ι → ℝ) (Q : ℝ) : 0 ≤ wfThreshold pτ q E Q :=
  Real.sInf_nonneg (fun _ ht => ht.1)

lemma sum_alloc (pτ : ℝ) (q E : ι → ℝ) (Q : ℝ) :
    ∑ i, wfAlloc pτ q E Q i = wfDemand pτ q E (wfThreshold pτ q E Q) := rfl

end RBADL_SYBIL

open RiskBasedADL RBADL_SYBIL in
theorem solution {N : Type*} [Fintype N] (pτ : ℝ) (hpτ : 0 < pτ)
    (qN EN : N → ℝ) (hqN : ∀ j, 0 ≤ qN j) (hEN : ∀ j, 0 < EN j)
    (qA EA : ℝ) (hqA : 0 ≤ qA) (hEA : 0 < EA)
    (K : ℕ) (hK : 0 < K) (qk Ek : Fin K → ℝ) (hsplit : IsSybilSplit qA EA qk Ek)
    (Q : ℝ) (hQ : 0 < Q) (hQ' : Q < ∑ j, qN j + qA) :
    wfAlloc pτ (Sum.elim qN fun _ : Unit => qA) (Sum.elim EN fun _ : Unit => EA) Q (Sum.inr ()) ≤
      ∑ k, wfAlloc pτ (Sum.elim qN qk) (Sum.elim EN Ek) Q (Sum.inr k) := by
  obtain ⟨hqk, hEk, hsq, hsE⟩ := hsplit
  set q1 : N ⊕ Unit → ℝ := Sum.elim qN fun _ : Unit => qA with hq1
  set E1 : N ⊕ Unit → ℝ := Sum.elim EN fun _ : Unit => EA with hE1
  set q2 : N ⊕ Fin K → ℝ := Sum.elim qN qk with hq2
  set E2 : N ⊕ Fin K → ℝ := Sum.elim EN Ek with hE2
  have hq1n : ∀ i, 0 ≤ q1 i := by rintro (j | u) <;> simp [hq1, hqN, hqA]
  have hE1p : ∀ i, 0 < E1 i := by rintro (j | u) <;> simp [hE1, hEN, hEA]
  have hq2n : ∀ i, 0 ≤ q2 i := by rintro (j | k) <;> simp [hq2, hqN, hqk]
  have hE2p : ∀ i, 0 < E2 i := by rintro (j | k) <;> simp [hE2, hEN, hEk]
  have hsum1 : ∑ i, q1 i = ∑ j, qN j + qA := by
    rw [Fintype.sum_sum_type]; simp [hq1]
  have hsum2 : ∑ i, q2 i = ∑ j, qN j + qA := by
    rw [Fintype.sum_sum_type]; simp [hq2, hsq]
  -- demands
  have hD1 := demand_thr pτ hpτ q1 E1 hq1n hE1p Q hQ.le (by rw [hsum1]; exact hQ')
  have hD2 := demand_thr pτ hpτ q2 E2 hq2n hE2p Q hQ.le (by rw [hsum2]; exact hQ')
  -- pointwise comparison of demands
  have hcmp : ∀ t, wfDemand pτ q1 E1 t ≤ wfDemand pτ q2 E2 t := by
    intro t
    unfold wfDemand
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hq1, hE1, hq2, hE2, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    have hsa : ∑ k, (qk k - Ek k / pτ * t) = qA - EA / pτ * t := by
      rw [Finset.sum_sub_distrib, hsq, ← Finset.sum_mul, ← Finset.sum_div, hsE]
    have h1 : qA - EA / pτ * t ≤ ∑ k, max (qk k - Ek k / pτ * t) 0 := by
      rw [← hsa]; exact Finset.sum_le_sum (fun k _ => le_max_left _ _)
    have h2 : (0:ℝ) ≤ ∑ k, max (qk k - Ek k / pτ * t) 0 :=
      Finset.sum_nonneg (fun k _ => le_max_right _ _)
    have := max_le h1 h2
    linarith
  -- threshold comparison
  have hthr : wfThreshold pτ q1 E1 Q ≤ wfThreshold pτ q2 E2 Q := by
    unfold wfThreshold
    refine csInf_le_csInf (thr_set_bdd pτ q1 E1 Q) (thr_set_nonempty pτ hpτ q2 E2 hE2p Q hQ.le) ?_
    intro t ht
    exact ⟨ht.1, le_trans (hcmp t) ht.2⟩
  -- totals
  have htot1 := sum_alloc pτ q1 E1 Q
  have htot2 := sum_alloc pτ q2 E2 Q
  rw [hD1, Fintype.sum_sum_type] at htot1
  rw [hD2, Fintype.sum_sum_type] at htot2
  simp only [Finset.univ_unique, Finset.sum_singleton] at htot1
  have hN : ∀ j, wfAlloc pτ q2 E2 Q (Sum.inl j) ≤ wfAlloc pτ q1 E1 Q (Sum.inl j) := by
    intro j
    unfold wfAlloc
    simp only [hq1, hE1, hq2, hE2, Sum.elim_inl]
    have hEj := hEN j
    have : EN j / pτ * wfThreshold pτ q1 E1 Q ≤ EN j / pτ * wfThreshold pτ q2 E2 Q :=
      mul_le_mul_of_nonneg_left hthr (by positivity)
    exact max_le_max (by linarith) le_rfl
  have hNs : ∑ j, wfAlloc pτ q2 E2 Q (Sum.inl j) ≤ ∑ j, wfAlloc pτ q1 E1 Q (Sum.inl j) :=
    Finset.sum_le_sum (fun j _ => hN j)
  have hdef : (default : Unit) = () := rfl
  simp only [hdef] at htot1
  linarith
