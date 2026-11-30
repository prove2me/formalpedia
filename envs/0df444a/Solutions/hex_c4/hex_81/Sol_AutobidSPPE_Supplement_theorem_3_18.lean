-- Prove2me | solution 1 for AutobidSPPE.Supplement.theorem_3_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:26.331737+00:00
-- url     : https://prove2.me/submissions/d0e26ce7-fd52-4a74-967e-a3a380a542cd

import Mathlib
import Definitions.hex_d8.hex_ca.Def_AutobidSPPE_Supplement_IsBayesianSPTE
import Definitions.hex_a4.hex_d2.Def_AutobidSPPE_Supplement_residualT
import Definitions.hex_a2.hex_3a.Def_AutobidSPPE_Supplement_iterateT
import Definitions.hex_ea.hex_68.Def_AutobidSPPE_Supplement_coefMax
open MeasureTheory ProbabilityTheory

namespace AutobidSPPE.T318
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

lemma pw_update_mem (α : Fin n → ℝ) (i : Fin n) (a : ℝ) (P : Finset (Fin n)) (hi : i ∈ P) :
    partWeight (Function.update α i a) P = a * partWeight (Function.update α i 1) P := by
  unfold partWeight
  have hc : i ∉ Pᶜ := by simpa using hi
  have e : ∀ b : ℝ, ∏ k ∈ Pᶜ, (1 - Function.update α i b k) = ∏ k ∈ Pᶜ, (1 - α k) :=
    fun b => Finset.prod_congr rfl (fun k hk => by
      rw [Function.update_of_ne (by rintro rfl; exact hc hk)])
  rw [Finset.prod_update_of_mem hi, Finset.prod_update_of_mem hi, e, e]
  ring

lemma pw_update_one_not_mem (α : Fin n → ℝ) (i : Fin n) (P : Finset (Fin n)) (hi : i ∉ P) :
    partWeight (Function.update α i 1) P = 0 := by
  unfold partWeight
  rw [Finset.prod_eq_zero (i := i) (Finset.mem_compl.2 hi) (by simp), mul_zero]

lemma allocT_not_mem (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n)
    (hi : i ∉ P) : allocT tie P v i = 0 := by
  unfold allocT; rw [if_neg (fun h => hi h.1)]

lemma spendT_update (μ : Measure (Fin n → ℝ)) (tie : TieRule n) (α : Fin n → ℝ) (i : Fin n)
    (a : ℝ) : spendT μ tie (Function.update α i a) i = a * spendT μ tie (Function.update α i 1) i := by
  unfold spendT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases hi : i ∈ P
  · rw [pw_update_mem α i a P hi]; ring
  · have : ∀ v, allocT tie P v i * highestOtherT P v i = 0 := fun v => by
      rw [allocT_not_mem tie P v i hi, zero_mul]
    simp [this]

lemma lossT_update (μ : Measure (Fin n → ℝ)) (tie : TieRule n) (α : Fin n → ℝ) (i : Fin n)
    (a : ℝ) : lossT μ tie (Function.update α i a) i = a * lossT μ tie (Function.update α i 1) i := by
  unfold lossT
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases hi : i ∈ P
  · rw [pw_update_mem α i a P hi]; ring
  · have : ∀ v, allocT tie P v i * v i = 0 := fun v => by
      rw [allocT_not_mem tie P v i hi, zero_mul]
    simp [this]

lemma sum_pw (α : Fin n → ℝ) : ∑ P : Finset (Fin n), partWeight α P = 1 := by
  have h := Finset.prod_add (fun j => α j) (fun j => 1 - α j) (Finset.univ : Finset (Fin n))
  rw [Finset.prod_eq_one (fun j _ => by ring), Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  unfold partWeight
  rw [Finset.compl_eq_univ_sdiff]

lemma partWeight_nonneg (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Finset (Fin n)) : 0 ≤ partWeight α P := by
  unfold partWeight
  exact mul_nonneg (Finset.prod_nonneg fun j _ => (hα j).1)
    (Finset.prod_nonneg fun j _ => by linarith [(hα j).2])

lemma cube_update (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) (a : ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : ∀ k, Function.update α j a k ∈ Set.Icc (0:ℝ) 1 := by
  intro k
  by_cases h : k = j
  · subst h; simpa using ha
  · rw [Function.update_of_ne h]; exact hα k

lemma wsum_le (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n)
    (F : Finset (Fin n) → ℝ) (c : ℝ) (hF : ∀ P, j ∈ P → F P ≤ c) :
    ∑ P, partWeight (Function.update α j 1) P * F P ≤ c := by
  calc ∑ P, partWeight (Function.update α j 1) P * F P
        ≤ ∑ P, partWeight (Function.update α j 1) P * c := by
          apply Finset.sum_le_sum; intro P _
          by_cases hj : j ∈ P
          · exact mul_le_mul_of_nonneg_left (hF P hj)
              (partWeight_nonneg _ (cube_update α hα j 1 ⟨zero_le_one, le_rfl⟩) P)
          · rw [pw_update_one_not_mem α j P hj]; simp
    _ = c := by rw [← Finset.sum_mul, sum_pw, one_mul]

lemma wsum_ge (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n)
    (F : Finset (Fin n) → ℝ) (c : ℝ) (hF : ∀ P, j ∈ P → c ≤ F P) :
    c ≤ ∑ P, partWeight (Function.update α j 1) P * F P := by
  calc c = ∑ P, partWeight (Function.update α j 1) P * c := by
          rw [← Finset.sum_mul, sum_pw, one_mul]
    _ ≤ ∑ P, partWeight (Function.update α j 1) P * F P := by
          apply Finset.sum_le_sum; intro P _
          by_cases hj : j ∈ P
          · exact mul_le_mul_of_nonneg_left (hF P hj)
              (partWeight_nonneg _ (cube_update α hα j 1 ⟨zero_le_one, le_rfl⟩) P)
          · rw [pw_update_one_not_mem α j P hj]; simp

/-! the scalar response -/
noncomputable def rr (ρ B : ℝ) : ℝ := if B ≤ ρ then 1 else ρ / B

lemma rr_mem (ρ B : ℝ) (hρ : 0 < ρ) : rr ρ B ∈ Set.Icc (0:ℝ) 1 := by
  unfold rr; split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have hB : 0 < B := hρ.trans h
    exact ⟨(div_pos hρ hB).le, by rw [div_le_one hB]; exact h.le⟩

lemma feas_iff (ρ B a : ℝ) (hρ : 0 < ρ) :
    (a ∈ Set.Icc (0:ℝ) 1 ∧ a * B ≤ ρ) ↔ a ∈ Set.Icc 0 (rr ρ B) := by
  unfold rr; split_ifs with h
  · constructor
    · exact fun h' => h'.1
    · intro ha
      refine ⟨ha, ?_⟩
      rcases le_or_gt B 0 with hB | hB
      · nlinarith [ha.1]
      · nlinarith [ha.2]
  · push Not at h
    have hB : 0 < B := hρ.trans h
    have h1 : ρ / B ≤ 1 := by rw [div_le_one hB]; exact h.le
    constructor
    · rintro ⟨ha, hab⟩
      exact ⟨ha.1, by rw [le_div_iff₀ hB]; exact hab⟩
    · rintro ⟨ha0, ha1⟩
      exact ⟨⟨ha0, ha1.trans h1⟩, by rw [le_div_iff₀ hB] at ha1; exact ha1⟩

lemma rr_lip (ρ B B' : ℝ) (hρ : 0 < ρ) : |rr ρ B - rr ρ B'| ≤ |B - B'| / ρ := by
  rw [le_div_iff₀ hρ]
  unfold rr
  split_ifs with h1 h2 h2
  · simp
  · push Not at h2
    have hB' : 0 < B' := hρ.trans h2
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hB']; exact h2.le)]
    rw [abs_of_nonpos (by linarith)]
    have : (1 - ρ / B') * ρ = (B' - ρ) * (ρ / B') := by field_simp
    rw [this]
    have h3 : ρ / B' ≤ 1 := by rw [div_le_one hB']; exact h2.le
    have h4 : 0 ≤ B' - ρ := by linarith
    nlinarith
  · push Not at h1
    have hB : 0 < B := hρ.trans h1
    rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hB]; exact h1.le)]
    rw [abs_of_nonneg (by linarith)]
    have : -(ρ / B - 1) * ρ = (B - ρ) * (ρ / B) := by field_simp; ring
    rw [this]
    have h3 : ρ / B ≤ 1 := by rw [div_le_one hB]; exact h1.le
    have h4 : 0 ≤ B - ρ := by linarith
    nlinarith
  · push Not at h1 h2
    have hB : 0 < B := hρ.trans h1
    have hB' : 0 < B' := hρ.trans h2
    have : ρ / B - ρ / B' = ρ * (B' - B) / (B * B') := by field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hρ, abs_of_pos (mul_pos hB hB'), abs_sub_comm B' B]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hB hB')]
    have h5 : ρ * ρ ≤ B * B' := by nlinarith
    have h6 : 0 ≤ |B - B'| := abs_nonneg _
    nlinarith

lemma prod_sub_le (s : Finset (Fin n)) (f g : Fin n → ℝ) (hf : ∀ k, |f k| ≤ 1)
    (hg : ∀ k, |g k| ≤ 1) :
    |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ ∑ k ∈ s, |f k - g k| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : |∏ k ∈ s, f k| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => hf k)
    have e : f a * ∏ k ∈ s, f k - g a * ∏ k ∈ s, g k =
        (f a - g a) * ∏ k ∈ s, f k + g a * (∏ k ∈ s, f k - ∏ k ∈ s, g k) := by ring
    rw [e]
    calc _ ≤ |(f a - g a) * ∏ k ∈ s, f k| + |g a * (∏ k ∈ s, f k - ∏ k ∈ s, g k)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ k ∈ s, f k| + |g a| * |∏ k ∈ s, f k - ∏ k ∈ s, g k| := by
          rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * 1 + 1 * ∑ k ∈ s, |f k - g k| :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul (hg a) ih (abs_nonneg _) zero_le_one)
      _ = _ := by ring

lemma pw_lip (x y : Fin n → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ k, y k ∈ Set.Icc (0:ℝ) 1) (P : Finset (Fin n)) :
    |partWeight x P - partWeight y P| ≤ ∑ k, |x k - y k| := by
  unfold partWeight
  have ab : ∀ k, |x k| ≤ 1 := fun k => abs_le.2 ⟨by linarith [(hx k).1], (hx k).2⟩
  have bb : ∀ k, |y k| ≤ 1 := fun k => abs_le.2 ⟨by linarith [(hy k).1], (hy k).2⟩
  have ab' : ∀ k, |1 - x k| ≤ 1 := fun k => abs_le.2 ⟨by linarith [(hx k).2], by linarith [(hx k).1]⟩
  have bb' : ∀ k, |1 - y k| ≤ 1 := fun k => abs_le.2 ⟨by linarith [(hy k).2], by linarith [(hy k).1]⟩
  have h1 := prod_sub_le P x y ab bb
  have h2 := prod_sub_le Pᶜ (fun k => 1 - x k) (fun k => 1 - y k) ab' bb'
  have hb : |∏ k ∈ Pᶜ, (1 - x k)| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => ab' k)
  have ha : |∏ k ∈ P, y k| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => bb k)
  have e : (∏ k ∈ P, x k) * ∏ k ∈ Pᶜ, (1 - x k) - (∏ k ∈ P, y k) * ∏ k ∈ Pᶜ, (1 - y k) =
      (∏ k ∈ P, x k - ∏ k ∈ P, y k) * ∏ k ∈ Pᶜ, (1 - x k) +
        (∏ k ∈ P, y k) * (∏ k ∈ Pᶜ, (1 - x k) - ∏ k ∈ Pᶜ, (1 - y k)) := by ring
  rw [e, ← Finset.sum_add_sum_compl P]
  have h2' : ∑ k ∈ Pᶜ, |(1 - x k) - (1 - y k)| = ∑ k ∈ Pᶜ, |x k - y k| := by
    refine Finset.sum_congr rfl (fun k _ => ?_); rw [abs_sub_comm]; ring_nf
  rw [h2'] at h2
  calc _ ≤ |(∏ k ∈ P, x k - ∏ k ∈ P, y k) * ∏ k ∈ Pᶜ, (1 - x k)| +
        |(∏ k ∈ P, y k) * (∏ k ∈ Pᶜ, (1 - x k) - ∏ k ∈ Pᶜ, (1 - y k))| := abs_add_le _ _
    _ = |∏ k ∈ P, x k - ∏ k ∈ P, y k| * |∏ k ∈ Pᶜ, (1 - x k)| +
        |∏ k ∈ P, y k| * |∏ k ∈ Pᶜ, (1 - x k) - ∏ k ∈ Pᶜ, (1 - y k)| := by
          rw [abs_mul, abs_mul]
    _ ≤ (∑ k ∈ P, |x k - y k|) * 1 + 1 * ∑ k ∈ Pᶜ, |x k - y k| :=
          add_le_add (mul_le_mul h1 hb (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            (mul_le_mul ha h2 (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end AutobidSPPE.T318

namespace AutobidSPPE.T318
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

/-- uniform law on `[0,c]` -/
noncomputable abbrev ν (c : ℝ) : Measure ℝ := cond volume (Set.Icc (0:ℝ) c)

lemma ν_prob (c : ℝ) (hc : 0 < c) : IsProbabilityMeasure (ν c) :=
  cond_isProbabilityMeasure_of_finite (by rw [Real.volume_Icc]; simpa using hc)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma valueLaw_eq_pi (vbar : Fin n → ℝ) : valueLaw vbar = Measure.pi (fun k => ν (vbar k)) := rfl

def Φ (i : Fin n) : (Fin n → ℝ) × ℝ → (Fin n → ℝ) := fun p => Function.update p.1 i p.2

lemma measurable_Φ (i : Fin n) : Measurable (Φ i) := measurable_update'

lemma map_Φ (μs : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (μs k)] (i : Fin n) :
    ((Measure.pi μs).prod (μs i)).map (Φ i) = Measure.pi μs := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_Φ i) (MeasurableSet.univ_pi hs)]
  have hpre : Φ i ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, t⟩
    simp only [Φ, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · have := h j; rw [Function.update_of_ne hj] at this; rw [Function.update_of_ne hj]; exact this
      · have := h i; simpa using this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · have := h1 j; rw [Function.update_of_ne hj] at this; rw [Function.update_of_ne hj]; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => μs j (Function.update s i Set.univ j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μs j (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma integral_split (μs : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (μs k)] (i : Fin n)
    (g : (Fin n → ℝ) → ℝ) (hg : AEStronglyMeasurable g (Measure.pi μs))
    (hgi : Integrable g (Measure.pi μs)) :
    ∫ u, g u ∂(Measure.pi μs) = ∫ x, ∫ t, g (Function.update x i t) ∂(μs i) ∂(Measure.pi μs) := by
  have hg' : AEStronglyMeasurable g (((Measure.pi μs).prod (μs i)).map (Φ i)) := by
    rwa [map_Φ μs i]
  have hgi' : Integrable g (((Measure.pi μs).prod (μs i)).map (Φ i)) := by rwa [map_Φ μs i]
  conv_lhs => rw [← map_Φ μs i]
  rw [integral_map (measurable_Φ i).aemeasurable hg']
  rw [integral_prod]
  · rfl
  · exact (integrable_map_measure hg' (measurable_Φ i).aemeasurable).1 hgi'

lemma ae_box (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) :
    ∀ᵐ v ∂(valueLaw vbar), ∀ k, v k ∈ Set.Icc (0:ℝ) (vbar k) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  rw [ae_all_iff]; intro k
  exact (Measure.tendsto_eval_ae_ae (μ := fun k => ν (vbar k)) (i := k)).eventually
    (ae_cond_mem measurableSet_Icc)

/-- `max_{k∈S} v_k` with `max ∅ = 0` -/
noncomputable def MS (S : Finset (Fin n)) (v : Fin n → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h v else 0

lemma measurable_MS (S : Finset (Fin n)) : Measurable (MS S) := by
  unfold MS
  by_cases h : S.Nonempty
  · simp only [h, dite_true]
    have := Finset.measurable_sup' h (f := fun j (v : Fin n → ℝ) => v j)
      (fun j _ => measurable_pi_apply j)
    convert this using 1; ext v; simp [Finset.sup'_apply]
  · simp only [h, dite_false]; exact measurable_const

lemma MS_update (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) (x : Fin n → ℝ) (t : ℝ) :
    MS S (Function.update x j t) = MS S x := by
  unfold MS; split_ifs with h
  · apply Finset.sup'_congr _ rfl; intro k hk
    rw [Function.update_of_ne (by rintro rfl; exact hj hk)]
  · rfl

lemma MS_nonneg (S : Finset (Fin n)) (v : Fin n → ℝ) (hv : ∀ k, 0 ≤ v k) : 0 ≤ MS S v := by
  unfold MS; split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact (hv k).trans (Finset.le_sup' v hk)
  · exact le_rfl

lemma MS_le (S : Finset (Fin n)) (v : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ k ∈ S, v k ≤ c) :
    MS S v ≤ c := by
  unfold MS; split_ifs with hS
  · exact Finset.sup'_le _ _ h
  · exact hc

lemma inner_int (c : ℝ) (hc : 0 < c) (m : ℝ) (hm : 0 ≤ m) :
    ∫ t, (if m ≤ t then m else 0) ∂(ν c) = m * max (1 - m / c) 0 := by
  have hfun : (fun t : ℝ => if m ≤ t then m else 0) = (Set.Ici m).indicator (fun _ => m) := by
    funext t; simp [Set.indicator, Set.mem_Ici]
  rw [hfun, integral_indicator_const _ measurableSet_Ici, measureReal_def, smul_eq_mul, mul_comm]
  congr 1
  rw [cond_apply measurableSet_Icc]
  rcases le_or_gt m c with h | h
  · have : Set.Icc (0:ℝ) c ∩ Set.Ici m = Set.Icc m c := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]; constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    rw [this, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
      max_eq_left (by rw [sub_nonneg, div_le_one hc]; exact h)]
    simp only [sub_zero]; field_simp
  · have : Set.Icc (0:ℝ) c ∩ Set.Ici m = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_empty_iff_false,
        iff_false]
      intro h'; linarith [h'.1.2, h'.2]
    rw [this, max_eq_right (by rw [sub_nonpos, le_div_iff₀ hc]; linarith)]
    simp

lemma winner_le (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (j : Fin n)
    (h : allocT tie P v j ≠ 0) : j ∈ P ∧ ∀ k ∈ P, v k ≤ v j := by
  unfold allocT at h
  split_ifs at h with hw
  · obtain ⟨hjP, hpick⟩ := hw
    have hne : (P.filter fun l => ∀ k ∈ P, v k ≤ v l).Nonempty := by
      obtain ⟨l, hlP, hl⟩ := Finset.exists_max_image P v ⟨j, hjP⟩
      exact ⟨l, by simpa [hlP] using hl⟩
    have hmem := tie.pick_mem _ hne
    rw [hpick] at hmem
    exact ⟨hjP, (Finset.mem_filter.1 hmem).2⟩
  · exact absurd rfl h

lemma allocT_cases (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (j : Fin n) :
    allocT tie P v j = 0 ∨ allocT tie P v j = 1 := by
  unfold allocT; split_ifs <;> simp

/-- the conditional spending coefficient of the auction is at most `cⱼ(P∖{j})` -/
lemma K_le_coef (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (P : Finset (Fin n)) (j : Fin n) :
    ∫ v, allocT tie P v j * highestOtherT P v j ∂(valueLaw vbar) ≤ coefT vbar j (P.erase j) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  haveI : IsProbabilityMeasure (valueLaw vbar) := by rw [valueLaw_eq_pi]; infer_instance
  set S := P.erase j with hS
  have hjS : j ∉ S := Finset.notMem_erase j P
  have hO : ∀ v, highestOtherT P v j = MS S v := fun v => rfl
  let g : (Fin n → ℝ) → ℝ := fun v => if MS S v ≤ v j then MS S v else 0
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le (measurable_MS S) (measurable_pi_apply j)) (measurable_MS S)
      measurable_const
  have hgi : Integrable g (valueLaw vbar) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (∑ k, vbar k) ?_
    filter_upwards [ae_box vbar hv] with v hv'
    have h0 := MS_nonneg S v (fun k => (hv' k).1)
    have h1 : MS S v ≤ ∑ k, vbar k := MS_le S v _ (Finset.sum_nonneg fun k _ => (hv k).le)
      (fun k _ => (hv' k).2.trans (Finset.single_le_sum (fun l _ => (hv l).le) (Finset.mem_univ k)))
    simp only [g]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    · simp only [norm_zero]; exact Finset.sum_nonneg fun k _ => (hv k).le
  have step1 : ∫ v, allocT tie P v j * highestOtherT P v j ∂(valueLaw vbar) ≤ ∫ v, g v ∂(valueLaw vbar) := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · filter_upwards [ae_box vbar hv] with v hv'
      have h0 := MS_nonneg S v (fun k => (hv' k).1)
      rcases allocT_cases tie P v j with h | h
      · simp [h]
      · simp only [Pi.zero_apply, h, one_mul, hO]; exact h0
    · filter_upwards [ae_box vbar hv] with v hv'
      have h0 := MS_nonneg S v (fun k => (hv' k).1)
      rcases allocT_cases tie P v j with h | h
      · simp only [h, zero_mul, g]; split_ifs <;> [exact h0; exact le_rfl]
      · obtain ⟨_, hw⟩ := winner_le tie P v j (by rw [h]; norm_num)
        have : MS S v ≤ v j := MS_le S v _ (hv' j).1
          (fun k hk => hw k (Finset.mem_of_mem_erase hk))
        simp only [h, one_mul, hO, g, if_pos this]; exact le_rfl
  refine step1.trans (le_of_eq ?_)
  rw [valueLaw_eq_pi] at hgi ⊢
  rw [integral_split _ j g hgm.aestronglyMeasurable hgi]
  show _ = ∫ v, MS S v * max (1 - MS S v / vbar j) 0 ∂(Measure.pi fun k => ν (vbar k))
  apply integral_congr_ae
  have hb := ae_box vbar hv
  rw [valueLaw_eq_pi] at hb
  filter_upwards [hb] with x hx
  have h0 := MS_nonneg S x (fun k => (hx k).1)
  have : (fun t => g (Function.update x j t)) = fun t => if MS S x ≤ t then MS S x else 0 := by
    funext t; simp only [g, MS_update S j hjS, Function.update_self]
  simp only [this]
  exact inner_int _ (hv j) _ h0

/-! measurability of the allocation -/
lemma meas_win (P F : Finset (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = F} := by
  have hle : ∀ k l : Fin n, Measurable fun v : Fin n → ℝ => v k ≤ v l := fun k l =>
    measurableSet_setOf.1 (measurableSet_le (measurable_pi_apply k) (measurable_pi_apply l))
  refine measurableSet_setOf.2 ?_
  simp only [Finset.ext_iff, Finset.mem_filter]
  exact Measurable.forall fun l => Measurable.iff
    (measurable_const.and (Measurable.forall fun k => measurable_const.imp (hle k l)))
    measurable_const

lemma meas_alloc (tie : TieRule n) (P : Finset (Fin n)) (j : Fin n) :
    Measurable fun v : Fin n → ℝ => allocT tie P v j := by
  set A := {v : Fin n → ℝ | j ∈ P ∧ tie.pick (P.filter fun l => ∀ k ∈ P, v k ≤ v l) = j}
  have hA : MeasurableSet A := by
    have : A = ⋃ F : Finset (Fin n),
        ({v | P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = F} ∩ {_v | j ∈ P ∧ tie.pick F = j}) := by
      ext v; simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨F, hF, h⟩; rw [hF]; exact h
    rw [this]; exact MeasurableSet.iUnion fun F => (meas_win P F).inter (MeasurableSet.const _)
  have : (fun v : Fin n → ℝ => allocT tie P v j) = A.indicator (fun _ => 1) := by
    funext v; unfold allocT; simp only [Set.indicator, A, Set.mem_setOf_eq]
  rw [this]; exact measurable_const.indicator hA

lemma ν_ne_zero (c : ℝ) (a b : ℝ) (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Icc 0 c)
    (s : Set ℝ) (hs : Set.Ioo a b ⊆ s) : ν c s ≠ 0 := by
  rw [cond_apply measurableSet_Icc]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_
  refine (lt_of_lt_of_le ?_ (measure_mono (Set.subset_inter hsub hs))).ne'
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)

/-- the won value of a participating bidder is strictly positive -/
lemma W_pos (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (P : Finset (Fin n)) (j : Fin n) (hj : j ∈ P) :
    0 < ∫ v, allocT tie P v j * v j ∂(valueLaw vbar) := by
  haveI : ∀ k, IsProbabilityMeasure (ν (vbar k)) := fun k => ν_prob _ (hv k)
  haveI : IsProbabilityMeasure (valueLaw vbar) := by rw [valueLaw_eq_pi]; infer_instance
  set c := vbar j / 2 with hc
  have hc0 : 0 < c := div_pos (hv j) two_pos
  let s : Fin n → Set ℝ := fun k => if k = j then Set.Ioi c else Set.Iio c
  let A := Set.univ.pi s
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun k => by
    simp only [s]; split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  have hfm : Measurable fun v : Fin n → ℝ => allocT tie P v j * v j :=
    (meas_alloc tie P j).mul (measurable_pi_apply j)
  have hfi : Integrable (fun v : Fin n → ℝ => allocT tie P v j * v j) (valueLaw vbar) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (vbar j) ?_
    filter_upwards [ae_box vbar hv] with v hv'
    rcases allocT_cases tie P v j with h | h
    · simp [h, (hv j).le]
    · rw [h, one_mul, Real.norm_eq_abs, abs_of_nonneg (hv' j).1]; exact (hv' j).2
  have hhi : Integrable (A.indicator fun _ => c) (valueLaw vbar) :=
    (integrable_const c).indicator hAm
  have hA_pos : 0 < (valueLaw vbar).real A := by
    rw [measureReal_def, valueLaw_eq_pi, Measure.pi_pi]
    refine ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
      (ENNReal.prod_ne_top fun k _ => measure_ne_top _ _)
    simp only [s]
    split_ifs with hk
    · subst hk
      exact ν_ne_zero _ c (vbar k) (by linarith) (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩) _
        (fun x hx => hx.1)
    · exact ν_ne_zero _ 0 (min c (vbar k)) (lt_min hc0 (hv k))
        (fun x hx => ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩) _
        (fun x hx => lt_of_lt_of_le hx.2 (min_le_left _ _))
  have hle : ∫ v, A.indicator (fun _ => c) v ∂(valueLaw vbar) ≤
      ∫ v, allocT tie P v j * v j ∂(valueLaw vbar) := by
    refine integral_mono_ae hhi hfi ?_
    filter_upwards [ae_box vbar hv] with v hv'
    by_cases hvA : v ∈ A
    · rw [Set.indicator_of_mem hvA]
      have hvj : c < v j := by have := hvA j (Set.mem_univ _); simpa [s] using this
      have hvk : ∀ k, k ≠ j → v k < c := fun k hk => by
        have := hvA k (Set.mem_univ _); simpa [s, hk] using this
      have hfilt : P.filter (fun l => ∀ k ∈ P, v k ≤ v l) = {j} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · rintro ⟨_, hl⟩
          by_contra hlj
          have := hl j hj
          linarith [hvk l hlj]
        · rintro rfl
          refine ⟨hj, fun k _ => ?_⟩
          by_cases hkj : k = l
          · rw [hkj]
          · linarith [hvk k hkj]
      have hal : allocT tie P v j = 1 := by
        unfold allocT
        rw [if_pos ⟨hj, by
          rw [hfilt]; exact Finset.mem_singleton.1 (tie.pick_mem {j} (Finset.singleton_nonempty j))⟩]
      rw [hal, one_mul]; exact hvj.le
    · rw [Set.indicator_of_notMem hvA]
      rcases allocT_cases tie P v j with h | h
      · simp [h]
      · rw [h, one_mul]; exact (hv' j).1
  refine lt_of_lt_of_le ?_ hle
  rw [integral_indicator_const _ hAm, smul_eq_mul]
  exact mul_pos hA_pos hc0

end AutobidSPPE.T318


namespace AutobidSPPE.T318
open AutobidSPPE AutobidSPPE.Supplement

variable {n : ℕ}

/-- the conditional (own-participation) spending `Bⱼ(α₋ⱼ)` -/
noncomputable def Bf (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) : ℝ :=
  spendT (valueLaw vbar) tie (Function.update α j 1) j

/-- the conditional won value `Vⱼ(α₋ⱼ)` -/
noncomputable def Vf (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) : ℝ :=
  -lossT (valueLaw vbar) tie (Function.update α j 1) j

/-- the auction spending coefficient with participation set `P` -/
noncomputable def Kf (vbar : Fin n → ℝ) (tie : TieRule n) (j : Fin n) (P : Finset (Fin n)) : ℝ :=
  ∫ v, allocT tie P v j * highestOtherT P v j ∂(valueLaw vbar)

lemma spend_upd (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    spendT (valueLaw vbar) tie (Function.update α j a) j = a * Bf vbar tie α j :=
  spendT_update _ _ _ _ _

lemma spend_eq (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    spendT (valueLaw vbar) tie α j = α j * Bf vbar tie α j := by
  conv_lhs => rw [← Function.update_eq_self j α]
  exact spend_upd _ _ _ _ _

lemma loss_upd (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    lossT (valueLaw vbar) tie (Function.update α j a) j = -(a * Vf vbar tie α j) := by
  rw [lossT_update]; unfold Vf; ring

lemma loss_eq (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    lossT (valueLaw vbar) tie α j = -(α j * Vf vbar tie α j) := by
  conv_lhs => rw [← Function.update_eq_self j α]
  exact loss_upd _ _ _ _ _

lemma resp_eq (vbar ρ : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) (hρ : 0 < ρ j) :
    responseT vbar ρ tie α j = rr (ρ j) (Bf vbar tie α j) := by
  unfold responseT
  have : {a | a ∈ Set.Icc (0:ℝ) 1 ∧ spendT (valueLaw vbar) tie (Function.update α j a) j ≤ ρ j} =
      Set.Icc 0 (rr (ρ j) (Bf vbar tie α j)) := by
    ext a; simp only [Set.mem_setOf_eq, spend_upd]; exact feas_iff _ _ _ hρ
  rw [this, csSup_Icc (rr_mem _ _ hρ).1]

lemma Bf_congr (vbar : Fin n → ℝ) (tie : TieRule n) (α β : Fin n → ℝ) (j : Fin n)
    (h : ∀ k, k ≠ j → α k = β k) : Bf vbar tie α j = Bf vbar tie β j := by
  unfold Bf
  have : Function.update α j 1 = Function.update β j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne hk, h k hk]
  rw [this]

lemma Bf_sum (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    Bf vbar tie α j = ∑ P, partWeight (Function.update α j 1) P * Kf vbar tie j P := rfl

lemma Vf_sum (vbar : Fin n → ℝ) (tie : TieRule n) (α : Fin n → ℝ) (j : Fin n) :
    Vf vbar tie α j = ∑ P, partWeight (Function.update α j 1) P *
      ∫ v, allocT tie P v j * v j ∂(valueLaw vbar) := by
  unfold Vf lossT; rw [neg_neg]

lemma Bf_le_coefMax (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) :
    Bf vbar tie α j ≤ coefMax vbar j := by
  rw [Bf_sum]
  refine wsum_le α hα j _ _ (fun P _ => (K_le_coef vbar hv tie P j).trans ?_)
  have hmem : P.erase j ∈ (Finset.univ.erase j).powerset :=
    Finset.mem_powerset.2 (Finset.erase_subset_erase j (Finset.subset_univ P))
  unfold coefMax
  exact Finset.le_sup' (coefT vbar j) hmem

lemma Vf_pos (vbar : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) :
    0 < Vf vbar tie α j := by
  rw [Vf_sum]
  set W : Finset (Fin n) → ℝ := fun P => ∫ v, allocT tie P v j * v j ∂(valueLaw vbar)
  have hne : (Finset.univ.filter (fun P : Finset (Fin n) => j ∈ P)).Nonempty :=
    ⟨{j}, by simp⟩
  have hw0 : 0 < (Finset.univ.filter (fun P : Finset (Fin n) => j ∈ P)).inf' hne W :=
    (Finset.lt_inf'_iff hne).2 (fun P hP => W_pos vbar hv tie P j (Finset.mem_filter.1 hP).2)
  exact lt_of_lt_of_le hw0 (wsum_ge α hα j W _ (fun P hP =>
    Finset.inf'_le W (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩)))

lemma resp_one (vbar ρ : Fin n → ℝ) (hv : ∀ k, 0 < vbar k) (hρ : ∀ k, 0 < ρ k) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) (hj : coefMax vbar j ≤ ρ j) :
    responseT vbar ρ tie α j = 1 := by
  rw [resp_eq _ _ _ _ _ (hρ j)]
  unfold rr
  rw [if_pos ((Bf_le_coefMax vbar hv tie α hα j).trans hj)]

lemma iter_succ (vbar ρ : Fin n → ℝ) (tie : TieRule n) (τ α0 : Fin n → ℝ) (t : ℕ) (k : Fin n) :
    iterateT vbar ρ tie τ α0 (t + 1) k = (1 - τ k) * iterateT vbar ρ tie τ α0 t k +
      τ k * responseT vbar ρ tie (iterateT vbar ρ tie τ α0 t) k := rfl

lemma iter_cube (vbar ρ : Fin n → ℝ) (hρ : ∀ k, 0 < ρ k) (tie : TieRule n) (τ : Fin n → ℝ)
    (hτ : ∀ j, 0 < τ j ∧ τ j ≤ 1) (α0 : Fin n → ℝ) (h0 : ∀ k, α0 k ∈ Set.Icc (0:ℝ) 1) :
    ∀ t, ∀ k, iterateT vbar ρ tie τ α0 t k ∈ Set.Icc (0:ℝ) 1 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro k
    rw [iter_succ, resp_eq _ _ _ _ _ (hρ k)]
    have hr := rr_mem (ρ k) (Bf vbar tie (iterateT vbar ρ tie τ α0 t) k) (hρ k)
    have ha := ih k
    have h1 : 0 ≤ 1 - τ k := by linarith [(hτ k).2]
    constructor
    · exact add_nonneg (mul_nonneg h1 ha.1) (mul_nonneg (hτ k).1.le hr.1)
    · nlinarith [mul_le_mul_of_nonneg_left ha.2 h1, mul_le_mul_of_nonneg_left hr.2 (hτ k).1.le]

lemma Bf_lip (vbar : Fin n → ℝ) (tie : TieRule n) (α β : Fin n → ℝ)
    (hα : ∀ k, α k ∈ Set.Icc (0:ℝ) 1) (hβ : ∀ k, β k ∈ Set.Icc (0:ℝ) 1) (j : Fin n) (d : ℝ)
    (hd : 0 ≤ d) (h : ∀ k, k ≠ j → |α k - β k| ≤ d) :
    |Bf vbar tie α j - Bf vbar tie β j| ≤ (n * ∑ P, |Kf vbar tie j P|) * d := by
  rw [Bf_sum, Bf_sum, ← Finset.sum_sub_distrib]
  have hα' := cube_update α hα j 1 ⟨zero_le_one, le_rfl⟩
  have hβ' := cube_update β hβ j 1 ⟨zero_le_one, le_rfl⟩
  have hpw : ∀ P, |partWeight (Function.update α j 1) P - partWeight (Function.update β j 1) P|
      ≤ n * d := by
    intro P
    refine (pw_lip _ _ hα' hβ' P).trans ?_
    calc ∑ k, |Function.update α j 1 k - Function.update β j 1 k| ≤ ∑ _k : Fin n, d := by
          apply Finset.sum_le_sum; intro k _
          by_cases hk : k = j
          · subst hk; simp [hd]
          · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact h k hk
      _ = n * d := by simp
  calc |∑ P, (partWeight (Function.update α j 1) P * Kf vbar tie j P -
          partWeight (Function.update β j 1) P * Kf vbar tie j P)|
        ≤ ∑ P, |partWeight (Function.update α j 1) P * Kf vbar tie j P -
          partWeight (Function.update β j 1) P * Kf vbar tie j P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P, (n * d) * |Kf vbar tie j P| := by
          apply Finset.sum_le_sum; intro P _
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hpw P) (abs_nonneg _)
    _ = (n * ∑ P, |Kf vbar tie j P|) * d := by rw [← Finset.mul_sum]; ring

theorem main_318 {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (hbud : ∃ i, ∀ j, j ≠ i → coefMax vbar j ≤ ρ j) :
    ∃ αstar : Fin n → ℝ, IsBayesianSPTE vbar ρ tie αstar ∧
      (∀ β, IsBayesianSPTE vbar ρ tie β → β = αstar) ∧
      ∀ τ : Fin n → ℝ, (∀ j, 0 < τ j ∧ τ j ≤ 1) →
        ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
          ∀ t : ℕ, ‖iterateT vbar ρ tie τ α0 t - αstar‖ ≤ C * q ^ t := by
  obtain ⟨i0, hi0⟩ := hbud
  set B0 := Bf vbar tie (fun _ => 1) i0 with hB0
  set αs : Fin n → ℝ := fun k => if k = i0 then rr (ρ i0) B0 else 1 with hαs
  have hs_i0 : αs i0 = rr (ρ i0) B0 := if_pos rfl
  have hs_j : ∀ k, k ≠ i0 → αs k = 1 := fun k hk => if_neg hk
  have hcube : ∀ k, αs k ∈ Set.Icc (0:ℝ) 1 := by
    intro k
    by_cases hk : k = i0
    · rw [hk, hs_i0]; exact rr_mem _ _ (hρ i0)
    · rw [hs_j k hk]; exact ⟨zero_le_one, le_rfl⟩
  have hBs : ∀ β : Fin n → ℝ, (∀ k, k ≠ i0 → β k = 1) → Bf vbar tie β i0 = B0 :=
    fun β hβ => Bf_congr vbar tie β _ i0 (fun k hk => hβ k hk)
  have hrrB : rr (ρ i0) B0 * B0 ≤ ρ i0 :=
    ((feas_iff _ _ _ (hρ i0)).2 ⟨(rr_mem _ _ (hρ i0)).1, le_rfl⟩).2
  refine ⟨αs, ⟨hcube, fun k => ?_⟩, ?_, ?_⟩
  · -- existence
    by_cases hk : k = i0
    · rw [hk]
      refine ⟨by rw [spend_eq, hs_i0, hBs αs hs_j]; exact hrrB, fun a ha hf => ?_⟩
      rw [spend_upd, hBs αs hs_j] at hf
      have hle := ((feas_iff _ _ _ (hρ i0)).1 ⟨ha, hf⟩).2
      have hV := (Vf_pos vbar hvbar tie αs hcube i0).le
      rw [loss_eq, loss_upd, hs_i0]
      nlinarith
    · have hsp : spendT (valueLaw vbar) tie αs k ≤ ρ k := by
        rw [spend_eq, hs_j k hk, one_mul]
        exact (Bf_le_coefMax vbar hvbar tie αs hcube k).trans (hi0 k hk)
      refine ⟨hsp, fun a ha _ => ?_⟩
      have hV := (Vf_pos vbar hvbar tie αs hcube k).le
      rw [loss_eq, loss_upd, hs_j k hk]
      nlinarith [ha.2]
  · -- uniqueness
    intro β hβ
    obtain ⟨hβc, hβe⟩ := hβ
    have hβj : ∀ k, k ≠ i0 → β k = 1 := by
      intro k hk
      have h1 := (hβe k).2 1 ⟨zero_le_one, le_rfl⟩ (by
        rw [spend_upd, one_mul]; exact (Bf_le_coefMax vbar hvbar tie β hβc k).trans (hi0 k hk))
      rw [loss_eq, loss_upd] at h1
      have hV := Vf_pos vbar hvbar tie β hβc k
      refine le_antisymm (hβc k).2 ?_
      nlinarith
    have hBβ := hBs β hβj
    have hβi : β i0 = rr (ρ i0) B0 := by
      have hf := (hβe i0).1
      rw [spend_eq, hBβ] at hf
      have h1 := ((feas_iff _ _ _ (hρ i0)).1 ⟨hβc i0, hf⟩).2
      have h2 := (hβe i0).2 (rr (ρ i0) B0) (rr_mem _ _ (hρ i0)) (by rw [spend_upd, hBβ]; exact hrrB)
      rw [loss_eq, loss_upd] at h2
      have hV := Vf_pos vbar hvbar tie β hβc i0
      refine le_antisymm h1 ?_
      nlinarith
    funext k
    by_cases hk : k = i0
    · rw [hk, hβi, hs_i0]
    · rw [hβj k hk, hs_j k hk]
  · -- geometric convergence
    intro τ hτ
    set L : ℝ := (n * ∑ P, |Kf vbar tie i0 P|) / ρ i0 with hL
    have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (hρ i0).le
    set M : ℝ := max 1 (2 * L) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hLM : 2 * L ≤ M := le_max_right _ _
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    set q0 : ℝ := Finset.univ.sup' hne (fun j => 1 - τ j) with hq0
    set q : ℝ := max (1 - τ i0 / 2) q0 with hq
    have hqj : ∀ j, 1 - τ j ≤ q := fun j =>
      (Finset.le_sup' (fun j => 1 - τ j) (Finset.mem_univ j)).trans (le_max_right _ _)
    have hqi : 1 - τ i0 / 2 ≤ q := le_max_left _ _
    have hqpos : 0 < q := lt_of_lt_of_le (by linarith [(hτ i0).2]) hqi
    have hqlt : q < 1 := by
      refine max_lt (by linarith [(hτ i0).1]) ?_
      exact (Finset.sup'_lt_iff hne).2 (fun j _ => by linarith [(hτ j).1])
    refine ⟨M, q, hqpos, hqlt, fun α0 h0 t => ?_⟩
    have hcubeT := iter_cube vbar ρ hρ tie τ hτ α0 h0
    have hrs : responseT vbar ρ tie αs i0 = αs i0 := by
      rw [resp_eq _ _ _ _ _ (hρ i0), hBs αs hs_j, hs_i0]
    have claim : ∀ t : ℕ, (∀ k, k ≠ i0 → 1 - iterateT vbar ρ tie τ α0 t k ≤ q ^ t) ∧
        |iterateT vbar ρ tie τ α0 t i0 - αs i0| ≤ M * q ^ t := by
      intro t
      induction t with
      | zero =>
        simp only [pow_zero, mul_one]
        refine ⟨fun k _ => by
          show 1 - α0 k ≤ 1
          linarith [(h0 k).1], ?_⟩
        show |α0 i0 - αs i0| ≤ M
        rw [abs_le]
        constructor <;> linarith [(h0 i0).1, (h0 i0).2, (hcube i0).1, (hcube i0).2]
      | succ t ih =>
        obtain ⟨ih1, ih2⟩ := ih
        set a := iterateT vbar ρ tie τ α0 t with ha
        have hqt : 0 ≤ q ^ t := pow_nonneg hqpos.le t
        refine ⟨fun k hk => ?_, ?_⟩
        · rw [iter_succ, resp_one vbar ρ hvbar hρ tie a (hcubeT t) k (hi0 k hk)]
          have e : 1 - ((1 - τ k) * a k + τ k * 1) = (1 - τ k) * (1 - a k) := by ring
          rw [e, pow_succ, mul_comm (q ^ t) q]
          have h1 : 0 ≤ 1 - τ k := by linarith [(hτ k).2]
          have h2 : 0 ≤ 1 - a k := by linarith [(hcubeT t k).2]
          exact mul_le_mul (hqj k) (ih1 k hk) h2 hqpos.le
        · rw [iter_succ]
          have hlip : |responseT vbar ρ tie a i0 - responseT vbar ρ tie αs i0| ≤ L * q ^ t := by
            rw [resp_eq _ _ _ _ _ (hρ i0), resp_eq _ _ _ _ _ (hρ i0)]
            refine (rr_lip _ _ _ (hρ i0)).trans ?_
            rw [div_le_iff₀ (hρ i0)]
            refine (Bf_lip vbar tie a αs (hcubeT t) hcube i0 (q ^ t) hqt (fun k hk => ?_)).trans
              (le_of_eq ?_)
            · rw [hs_j k hk, abs_sub_comm, abs_of_nonneg (by linarith [(hcubeT t k).2])]
              exact ih1 k hk
            · rw [hL]; field_simp
              exact (mul_div_cancel_right₀ _ (hρ i0).ne').symm
          rw [hrs] at hlip
          have e : (1 - τ i0) * a i0 + τ i0 * responseT vbar ρ tie a i0 - αs i0 =
              (1 - τ i0) * (a i0 - αs i0) + τ i0 * (responseT vbar ρ tie a i0 - αs i0) := by ring
          rw [e]
          have h1 : 0 ≤ 1 - τ i0 := by linarith [(hτ i0).2]
          have hτ0 := (hτ i0).1
          calc |(1 - τ i0) * (a i0 - αs i0) + τ i0 * (responseT vbar ρ tie a i0 - αs i0)|
              ≤ (1 - τ i0) * |a i0 - αs i0| + τ i0 * |responseT vbar ρ tie a i0 - αs i0| := by
                refine (abs_add_le _ _).trans (le_of_eq ?_)
                rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos hτ0]
            _ ≤ (1 - τ i0) * (M * q ^ t) + τ i0 * (L * q ^ t) :=
                add_le_add (mul_le_mul_of_nonneg_left ih2 h1)
                  (mul_le_mul_of_nonneg_left hlip hτ0.le)
            _ ≤ (1 - τ i0 / 2) * (M * q ^ t) := by nlinarith [mul_nonneg hτ0.le hqt]
            _ ≤ q * (M * q ^ t) :=
                mul_le_mul_of_nonneg_right hqi (mul_nonneg (by linarith) hqt)
            _ = M * q ^ (t + 1) := by ring
    have hMq : 0 ≤ M * q ^ t := mul_nonneg (by linarith) (pow_nonneg hqpos.le t)
    refine (pi_norm_le_iff_of_nonneg hMq).2 (fun k => ?_)
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hk : k = i0
    · rw [hk]; exact (claim t).2
    · rw [hs_j k hk, abs_sub_comm, abs_of_nonneg (by linarith [(hcubeT t k).2])]
      exact ((claim t).1 k hk).trans (le_mul_of_one_le_left (pow_nonneg hqpos.le t) hM1)

end AutobidSPPE.T318

open AutobidSPPE AutobidSPPE.Supplement

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (hbud : ∃ i, ∀ j, j ≠ i → coefMax vbar j ≤ ρ j) :
    ∃ αstar : Fin n → ℝ, IsBayesianSPTE vbar ρ tie αstar ∧
      (∀ β, IsBayesianSPTE vbar ρ tie β → β = αstar) ∧
      ∀ τ : Fin n → ℝ, (∀ j, 0 < τ j ∧ τ j ≤ 1) →
        ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
          ∀ t : ℕ, ‖iterateT vbar ρ tie τ α0 t - αstar‖ ≤ C * q ^ t :=
  AutobidSPPE.T318.main_318 hn vbar ρ hvbar hρ tie hbud

