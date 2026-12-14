-- Prove2me | solution 1 for ArbLindbladLearn.fact_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:19:05.119901+00:00
-- url     : https://prove2.me/submissions/9310d4e0-e458-4fb6-b7c6-a5b6941a73dc

import Mathlib
import Definitions.hex_5a.hex_4c.Def_ArbLindbladLearn_lowerMedian
open ProbabilityTheory MeasureTheory ArbLindbladLearn
open scoped ENNReal NNReal
noncomputable section
namespace RobustMean

def bad (μ η x : ℝ) : ℝ := if η < |x-μ| then 1 else 0

lemma median_bad {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (μ η : ℝ)
    (h : η < |lowerMedian K v - μ|) :
    (K:ℝ)/2 ≤ ∑ k, bad μ η (v k) := by
  let l := (List.ofFn v).insertionSort (· ≤ ·)
  have hlen : l.length = K := by simp [l]
  let j : Fin l.length := ⟨(K-1)/2, by omega⟩
  have he : l.get j = lowerMedian K v := by
    change l.get j = l.getD _ _
    rw [List.getD_eq_getElem _ _ (by omega)]; rfl
  have hmono : Monotone l.get := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl|hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (List.pairwise_insertionSort (· ≤ ·) (List.ofFn v))
        a b a.isLt b.isLt hlt
  have eq : ∑ k, bad μ η (v k) = ∑ k, bad μ η (l.get k) := by
    have hp := ((List.perm_insertionSort (· ≤ ·) (List.ofFn v)).map (bad μ η)).sum_eq
    change (l.map _).sum = _ at hp
    conv_lhs at hp => rw [← List.ofFn_get l]
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using hp.symm
  rw [eq]
  have bound (s : Finset (Fin l.length)) (hc : K ≤ 2 * s.card)
      (hs : ∀ i ∈ s, η < |l.get i - μ|) :
      (K:ℝ)/2 ≤ ∑ i, bad μ η (l.get i) := by
    calc
      _ ≤ (s.card : ℝ) := by
        have : (K:ℝ) ≤ 2 * s.card := by exact_mod_cast hc
        linarith
      _ = ∑ _i ∈ s, (1 : ℝ) := by simp
      _ = ∑ i ∈ s, bad μ η (l.get i) :=
        Finset.sum_congr rfl fun i hi => (if_pos (hs i hi)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by unfold bad; split <;> norm_num)
  rw [← he] at h
  rcases lt_abs.mp h with h|h
  · refine bound (Finset.Ici j) (by rw [Fin.card_Ici]; unfold j; simp; omega) ?_
    intro i hi
    exact lt_abs.mpr (.inl (h.trans_le (sub_le_sub_right (hmono (Finset.mem_Ici.mp hi)) _)))
  · refine bound (Finset.Iic j) (by rw [Fin.card_Iic]; unfold j; simp; omega) ?_
    intro i hi
    exact lt_abs.mpr (.inr (h.trans_le (neg_le_neg (sub_le_sub_right (hmono (Finset.mem_Iic.mp hi)) _))))
end RobustMean
namespace RobustMean

lemma block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (Y : Fin m → Ω → ℝ) (Z : Ω → ℝ) (μ σ η : ℝ)
    (hind : iIndepFun Y P) (hid : ∀ i, IdentDistrib (Y i) Z P P) (hL2 : MemLp Z 2 P)
    (hμ : ∫ ω, Z ω ∂P = μ) (hσ : ∫ ω, Z ω ^ 2 ∂P ≤ σ ^ 2)
    (hη : 0 < η) (hm : ⌈4 * σ ^ 2 / η ^ 2⌉₊ ≤ m) :
    (∫ ω, bad μ η ((∑ i, Y i ω) / m) ∂P) ≤ 1 / 4 := by
  have hm' : 4 * σ ^ 2 ≤ (m : ℝ) * η ^ 2 :=
    (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  by_cases hzero : m = 0
  · have hv := variance_nonneg Z P
    rw [variance_eq_sub hL2, hμ] at hv
    simp only [Pi.pow_apply] at hv
    rw [hzero, Nat.cast_zero, zero_mul] at hm'
    have hμ0 : μ = 0 := by nlinarith
    simp [hzero, bad, hμ0, not_lt.mpr hη.le]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hY (i : Fin m) : MemLp (Y i) 2 P := (hid i).symm.memLp_snd hL2
  let S := ∑ i, Y i
  have hs : MemLp S 2 P := by
    simpa [S, ← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => hY i)
  have hmean : ∫ ω, S ω ∂P = m * μ := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp [fun i => (hid i).integral_eq, hμ]
  have hv : variance S P ≤ m * σ ^ 2 := by
    rw [IndepFun.variance_sum (s := Finset.univ) (X := Y)
      (fun i _ => hY i) (fun _ _ _ _ hij => hind.indepFun hij)]
    simp only [fun i => (hid i).variance_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      ((variance_le_expectation_sq hL2.aestronglyMeasurable).trans hσ) hmpos.le
  rw [variance_eq_integral hs.aemeasurable, hmean] at hv
  calc
    _ ≤ ∫ ω, (S ω - m * μ) ^ 2 / ((m : ℝ) * η) ^ 2 ∂P := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
        ((hs.sub (memLp_const ((m : ℝ) * μ))).integrable_sq.div_const _)
        (Filter.Eventually.of_forall fun ω => ?_)
      · change 0 ≤ bad μ η ((∑ i, Y i ω) / m)
        unfold bad
        split <;> norm_num
      change bad μ η ((∑ i, Y i ω) / m) ≤ (S ω - m * μ) ^ 2 / ((m : ℝ) * η) ^ 2
      rw [← Finset.sum_apply]
      change bad μ η (S ω / m) ≤ _
      unfold bad
      split
      · rename_i h
        have he : S ω / m - μ = (S ω - m * μ) / m := by field_simp
        rw [he, abs_div, abs_of_pos hmpos, lt_div_iff₀ hmpos, mul_comm] at h
        rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs (S ω - m * μ)]
        exact pow_le_pow_left₀ (by positivity) h.le 2
      positivity
    _ ≤ 1 / 4 := by
      rw [integral_div, div_le_iff₀ (by positivity)]
      exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_left hm' hmpos.le])

end RobustMean
namespace RobustMean
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {K m : ℕ}

lemma group_bound (Y : Fin K × Fin m → Ω → ℝ) (hY : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) (F : Fin K → (Fin m → ℝ) → ℝ) (hf : ∀ k, Measurable (F k))
    (hg : ∀ k, HasSubgaussianMGF (fun ω => F k (fun i => Y (k,i) ω)) (1/4) P)
    (s : Finset (Fin K)) :
    HasSubgaussianMGF (fun ω => ∑ k ∈ s, F k (fun i => Y (k,i) ω)) (s.card * (1/4)) P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let S : Finset (Fin K × Fin m) := {a} ×ˢ Finset.univ
    let T : Finset (Fin K × Fin m) := s ×ˢ Finset.univ
    have hd : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨k,j⟩ hk hj
      simp [S] at hk
      exact ha (hk ▸ (Finset.mem_product.mp hj).1)
    let f := fun (x : S → ℝ) => F a (fun i => x ⟨(a,i), by simp [S]⟩)
    let g := fun (x : T → ℝ) => ∑ k : s, F k (fun i => x ⟨(k,i), Finset.mem_product.mpr ⟨k.prop, Finset.mem_univ _⟩⟩)
    have hf' : Measurable f := (hf a).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    have hg' : Measurable g := Finset.measurable_fun_sum _ fun k _ =>
      (hf k).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    have hi := (hY.indepFun_finset₀ S T hd hmeas).comp hf' hg'
    have hi' : IndepFun (fun ω => F a (fun i => Y (a,i) ω))
        (fun ω => ∑ k ∈ s, F k (fun i => Y (k,i) ω)) P := by
      have ee : g ∘ (fun ω (i : T) => Y i ω) =
          (fun ω => ∑ k ∈ s, F k (fun i => Y (k,i) ω)) := by
        funext ω
        exact Finset.sum_attach s (fun k => F k (fun i => Y (k,i) ω))
      rw [ee] at hi
      exact hi
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (s.card * (1 / 4) : ℝ≥0)]
    exact (hg a).add_of_indepFun ih hi'

lemma median_prob (Y : Fin K × Fin m → Ω → ℝ) (hY : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) (μ η : ℝ) (hK : 0 < K)
    (he : ∀ k, (∫ ω, bad μ η ((∑ i, Y (k,i) ω) / m) ∂P) ≤ 1 / 4) :
    P.real {ω | η < |lowerMedian K (fun k => (∑ i, Y (k,i) ω) / m) - μ|} ≤
      Real.exp (-(K:ℝ) / 8) := by
  let B := fun x : Fin m → ℝ => bad μ η ((∑ i, x i) / m)
  have hB : Measurable B := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt measurable_const (by fun_prop)
  let V := fun (k : Fin K) (ω : Ω) (i : Fin m) => Y (k,i) ω
  let e := fun k => ∫ ω, B (V k ω) ∂P
  let F := fun k x => B x - e k
  have hf : ∀ k, Measurable (F k) := fun k => hB.sub_const _
  have hsub (k : Fin K) : HasSubgaussianMGF (fun ω => F k (V k ω)) (1/4) P := by
    have hm : AEMeasurable (fun ω => B (V k ω)) P :=
      hB.comp_aemeasurable (aemeasurable_pi_lambda _ fun i => hmeas _)
    have hb : ∀ᵐ ω ∂P, B (V k ω) ∈ Set.Icc (0:ℝ) 1 := by
      apply Filter.Eventually.of_forall
      intro ω
      unfold B bad; split <;> norm_num
    have h := hasSubgaussianMGF_of_mem_Icc hm hb
    norm_num at h
    exact h
  have hsum := group_bound Y hY hmeas F hf hsub Finset.univ
  have htail := hsum.measure_ge_le (show (0:ℝ) ≤ K / 4 by positivity)
  refine le_trans (measureReal_mono ?_) (htail.trans_eq ?_)
  · intro ω ho
    change (K:ℝ)/4 ≤ ∑ k, (B (V k ω) - e k)
    rw [Finset.sum_sub_distrib]
    have hb : (K:ℝ)/2 ≤ ∑ k, B (V k ω) := median_bad hK _ μ η ho
    have hh : ∑ k, e k ≤ (K:ℝ)/4 := by
      refine (Finset.sum_le_sum (s := Finset.univ) fun k _ => he k).trans_eq ?_
      simp; ring
    linarith
  · simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring
end RobustMean
open RobustMean
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ σ η δ : ℝ) (m : ℕ)
    (hind : ProbabilityTheory.iIndepFun
      (fun i : Fin (⌈8 * Real.log (1 / δ)⌉₊ * m) => X i) P)
    (hid : ∀ i < ⌈8 * Real.log (1 / δ)⌉₊ * m, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hL2 : MeasureTheory.MemLp (X 0) 2 P) (hμ : ∫ ω, X 0 ω ∂P = μ)
    (hσ : ∫ ω, X 0 ω ^ 2 ∂P ≤ σ ^ 2) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : ⌈4 * σ ^ 2 / η ^ 2⌉₊ ≤ m) :
    P {ω | η < |batchMedian X ⌈8 * Real.log (1 / δ)⌉₊ m ω - μ|} ≤ ENNReal.ofReal δ ∧
      ((⌈8 * Real.log (1 / δ)⌉₊ * ⌈4 * σ ^ 2 / η ^ 2⌉₊ : ℕ) : ℝ) ≤
        (8 * Real.log (1 / δ) + 1) * (4 * σ ^ 2 / η ^ 2 + 1) := by
  let K := ⌈8 * Real.log (1 / δ)⌉₊
  have hl := Real.log_pos ((lt_div_iff₀ hδ0).mpr (by simpa))
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  constructor
  · let Y := fun p : Fin K × Fin m => X (finProdFinEquiv p)
    have hY : iIndepFun Y P := hind.precomp finProdFinEquiv.injective
    have hd (p : Fin K × Fin m) : IdentDistrib (Y p) (X 0) P P := hid _ (finProdFinEquiv p).isLt
    have hb (k : Fin K) : (∫ ω, bad μ η ((∑ i, Y (k,i) ω) / m) ∂P) ≤ 1 / 4 := by
      refine block P (fun i => Y (k,i)) (X 0) μ σ η ?_ (fun i => hd _) hL2 hμ hσ hη hm
      exact hY.precomp (show Function.Injective (fun i : Fin m => (k,i)) from fun _ _ e => (Prod.mk.inj e).2)
    have ht := median_prob Y hY (fun i => (hd i).aemeasurable_fst) μ η hk hb
    have he (k : Fin K) (ω : Ω) : ∑ i, Y (k,i) ω = ∑ i ∈ Finset.range m, X (k*m+i) ω := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => X (k*m+i) ω)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Y, finProdFinEquiv_apply_val, Nat.mul_comm m, Nat.add_comm i.val]
    simp_rw [he] at ht
    rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) hδ0.le]
    refine ht.trans ?_
    rw [← Real.le_log_iff_exp_le hδ0]
    have hn : 8 * Real.log (1 / δ) ≤ (K:ℝ) := Nat.le_ceil _
    rw [one_div, Real.log_inv] at hn
    linarith
  · push_cast
    exact mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le
      (Nat.ceil_lt_add_one (by positivity)).le (by positivity) (by positivity)
