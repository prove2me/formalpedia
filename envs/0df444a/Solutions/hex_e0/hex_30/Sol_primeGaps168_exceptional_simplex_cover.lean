-- Prove2me | solution 1 for primeGaps168_exceptional_simplex_cover
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:08:54.277961+00:00
-- url     : https://prove2.me/submissions/aa7af956-ae03-483d-a518-ca21609f5699

import Mathlib
open MeasureTheory Finset

/- Volume estimate for the exceptional-coordinate support of an even-factor
   integral in the prime gap sieve. No symmetry of the density is needed. -/
theorem solution (n : ℕ) (l d C : ℝ) (_hd : 0 ≤ d) (hc : 0 ≤ C)
    (hr : 0 ≤ 1 - ((n+1 : ℕ) : ℝ)*l - d)
    (f : (Fin n → ℝ) → ℝ)
    (hs : ∀ x, f x ≠ 0 →
      let z : Fin (n+1) → ℝ := Fin.snoc x (1 - ∑ j, x j)
      (∀ j, l ≤ z j) ∧ (∃ i, l+d ≤ z i) ∧ |f x| ≤ C) :
    |∫ x, f x| ≤ C * (((n+1 : ℕ) : ℝ) *
      ((1 - ((n+1 : ℕ) : ℝ)*l - d)^n / (n.factorial : ℝ))) := by
  let S (n : ℕ) (r : ℝ) := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}
  have vol (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      volume (S n r) = ENNReal.ofReal (r^n / (n.factorial : ℝ)) := by
    induction n generalizing r with
    | zero =>
      have he : S 0 r = Set.pi Set.univ (fun _ => Set.univ) := by
        ext x
        simp [S,hr]
      rw [he, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_pi]
      simp
    | succ n ih =>
      let T := {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧
        p.1 + ∑ i, p.2 i ≤ r}
      have hm : MeasurableSet T := by
        unfold T
        simp only [Set.ofPred_and, Set.ofPred_forall]
        exact (measurableSet_le measurable_const measurable_fst).inter
          ((MeasurableSet.iInter fun i => measurableSet_le measurable_const
            ((measurable_pi_apply i).comp measurable_snd)).inter
              (measurableSet_le (show Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ i, p.2 i) by fun_prop) measurable_const))
      have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
      have he : S (n+1) r =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' T := by
        ext x
        change ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r) ↔
          (0 ≤ x 0 ∧ (∀ i : Fin n, 0 ≤ x ((0 : Fin (n+1)).succAbove i)) ∧
          x 0 + ∑ i : Fin n, x ((0 : Fin (n+1)).succAbove i) ≤ r)
        simp only [Fin.zero_succAbove, Fin.sum_univ_succ, Fin.forall_fin_succ, and_assoc]
      rw [he,hp.measure_preimage hm.nullMeasurableSet,
        show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        Measure.prod_apply hm]
      have slice (t : ℝ) : volume (Prod.mk t ⁻¹' T) =
          (Set.Icc 0 r).indicator (fun u => ENNReal.ofReal ((r-u)^n / (n.factorial : ℝ))) t := by
        by_cases ht : t ∈ Set.Icc 0 r
        · have hs' : Prod.mk t ⁻¹' T = S n (r-t) := by
            ext y
            simp only [T,S,Set.mem_preimage,Set.mem_ofPred_eq,ht.1,true_and,le_sub_iff_add_le',
              add_comm t]
          rw [hs', ih _ (sub_nonneg.mpr ht.2), Set.indicator_of_mem ht]
        · have hz : Prod.mk t ⁻¹' T = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro y hy
            exact ht ⟨hy.1, (le_add_of_nonneg_right (sum_nonneg fun i _ => hy.2.1 i)).trans hy.2.2⟩
          rw [hz,measure_empty,Set.indicator_of_notMem ht]
      simp_rw [slice]
      rw [lintegral_indicator measurableSet_Icc]
      have hi : IntegrableOn (fun t : ℝ => (r-t)^n / (n.factorial : ℝ)) (Set.Icc 0 r) :=
        (show Continuous (fun t : ℝ => (r-t)^n / (n.factorial : ℝ)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
      have hn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 r)] fun t => (r-t)^n / (n.factorial : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_comp_sub_left (fun t => t^n) r,
        integral_pow,sub_zero,sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ]
      congr 1
      push_cast
      rw [div_div]

  let r := 1 - ((n+1 : ℕ) : ℝ)*l - d
  let L (i j : Fin (n+1)) := l + if j = i then d else 0
  have mass (i : Fin (n+1)) : (∑ j, L i j) = ((n+1:ℕ):ℝ)*l + d := by
    simp [L,sum_add_distrib,nsmul_eq_mul]
  let B (i : Fin (n+1)) :=
    (fun x : Fin n → ℝ => (fun j : Fin n => -L i j.castSucc) + x) ⁻¹' S n r
  have hb (i : Fin (n+1)) : volume (B i) = ENNReal.ofReal (r^n / (n.factorial : ℝ)) := by
    unfold B
    rw [measure_preimage_add,vol n r hr]
  have hcover (x : Fin n → ℝ) (hx : x ∉ ⋃ i, B i) : f x = 0 := by
    by_contra hn
    obtain ⟨hl,⟨i,hi⟩,_⟩ := hs x hn
    have hz (j : Fin (n+1)) :
        L i j ≤ (Fin.snoc x (1 - ∑ k, x k) : Fin (n+1) → ℝ) j := by
      by_cases hj : j = i
      · subst j; simpa only [L,ite_true] using hi
      · simpa only [L,if_neg hj,add_zero] using hl j
    apply hx
    apply Set.mem_iUnion.mpr
    refine ⟨i,fun j => ?_,?_⟩
    · simp only [Pi.add_apply,neg_add_eq_sub,sub_nonneg]
      simpa only [Fin.snoc_castSucc] using hz j.castSucc
    · have hlast := hz (Fin.last n)
      rw [Fin.snoc_last] at hlast
      have hm := mass i
      rw [Fin.sum_univ_castSucc] at hm
      simp only [Pi.add_apply,sum_add_distrib,sum_neg_distrib,r]
      linarith
  have hv : volume (⋃ i, B i) ≤ ENNReal.ofReal (((n+1:ℕ):ℝ) * (r^n / (n.factorial:ℝ))) := by
    refine (measure_iUnion_fintype_le volume B).trans ?_
    simp only [hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have hC : ∀ x ∈ ⋃ i, B i, ‖f x‖ ≤ C := by
    intro x _
    rw [Real.norm_eq_abs]
    by_cases h : f x = 0
    · rwa [h,abs_zero]
    exact (hs x h).2.2
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (lt_of_le_of_lt hv ENNReal.ofReal_lt_top) hC
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcover,Real.norm_eq_abs,
    measureReal_def] at hi
  have hr' : 0 ≤ r := hr
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
      (ENNReal.toReal_ofReal (by positivity))) hc)
