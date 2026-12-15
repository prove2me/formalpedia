-- Prove2me | solution 1 for MayersUSQC.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:34:31.210844+00:00
-- url     : https://prove2.me/submissions/0ab59471-ff53-44de-9518-a8af6b92be07

import Mathlib
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

open MayersUSQC MeasureTheory ProbabilityTheory
open scoped BigOperators

private lemma oneLabel (w : Label → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (L : Label) (t : ℝ) :
    ∑ j, w j * Real.exp (t * ((if j = L then 1 else 0) - w L)) ≤ Real.exp (t^2 / 8) := by
  let : MeasurableSpace Label := ⊤
  let : MeasurableSingletonClass Label := ⟨fun _ => trivial⟩
  let p := PMF.ofFintype (fun j => ENNReal.ofReal (w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), hs, ENNReal.ofReal_one])
  have he (j : Label) : (p j).toReal = w j := ENNReal.toReal_ofReal (hw j)
  let X : Label → ℝ := fun j => if j = L then 1 else 0
  have hm : ∫ j, X j ∂p.toMeasure = w L := by
    rw [PMF.integral_eq_sum]
    simp [he, X, smul_eq_mul, mul_ite]
  have hb : ∀ᵐ j ∂p.toMeasure, X j ∈ Set.Icc (0 : ℝ) 1 := by
    apply Filter.Eventually.of_forall
    intro j
    unfold X
    split <;> simp
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_countable X).aemeasurable hb).mgf_le t
  rw [mgf, PMF.integral_eq_sum] at h
  simp only [hm, he, smul_eq_mul, sub_zero, nnnorm_one, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  convert h using 2
  norm_num
  ring

private lemma tailBound {D : Type*} [Fintype D] [DecidableEq D] (e : D → ZMod 2)
    (w : Label → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (L : Label) (t r : ℝ) (A : (D → Label) → Prop) [DecidablePred A]
    (ha : ∀ ℓ, A ℓ → r ≤ t * ((labelErrors e ℓ L : ℝ) -
      ((Finset.univ.filter fun i => e i ≠ 0).card : ℝ) * w L)) :
    (∑ ℓ, if A ℓ then ∏ i, w (ℓ i) else 0) ≤
      Real.exp (((Finset.univ.filter fun i => e i ≠ 0).card : ℝ) * (t^2/8) - r) := by
  let f (i : D) (j : Label) := if e i ≠ 0 then (if j = L then (1:ℝ) else 0) - w L else 0
  let g (i : D) := if e i ≠ 0 then t^2/8 else 0
  have hf (ℓ : D → Label) : ∑ i, f i (ℓ i) =
      (labelErrors e ℓ L : ℝ) - ((Finset.univ.filter fun i => e i ≠ 0).card : ℝ) * w L := by
    unfold labelErrors
    rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : e i = 0 <;> simp [f, hi]
  have hg : ∑ i, g i = ((Finset.univ.filter fun i => e i ≠ 0).card : ℝ) * (t^2/8) := by
    unfold g
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul, ← hg, Real.exp_sum]
  let u (i : D) (j : Label) := w j * Real.exp (t * f i j)
  refine le_trans (b := ∏ i, ∑ j, u i j) ?_ ?_
  · rw [Fintype.prod_sum u]
    apply Finset.sum_le_sum
    intro ℓ _
    simp only [u, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hf]
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ha ℓ h))
        (Finset.prod_nonneg fun _ _ => hw _)
    · rw [zero_mul]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => hw _) (Real.exp_pos _).le
  · apply Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw j) (Real.exp_pos _).le)
    intro i _
    by_cases hi : e i = 0
    · simp [f, g, hi, hs]
    · simpa [u, f, g, hi] using oneLabel w hw hs L t

private lemma exponentBound (δ β p n s t b : ℝ) (ha : 0 < 2*δ+β)
    (ht : (t = -(4*β*p/(2*δ+β)) ∧ b = δ) ∨
          (t = 4*β*p/(2*δ+β) ∧ b = δ+β))
    (hc : (s - (2*δ+β)*n/2) * (t^2/8 + t*p) ≤ 0) :
    s * (t^2/8) - t * (b*p*n-s*p) ≤ -β^2*p^2/(2*δ+β)*n := by
  have he : s * (t^2/8) - t * (b*p*n-s*p) =
      (s - (2*δ+β)*n/2) * (t^2/8 + t*p) + -β^2*p^2/(2*δ+β)*n := by
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> field_simp <;> ring
  rw [he]
  exact add_le_of_nonpos_left hc

open Classical in
theorem solution {D : Type*} [Fintype D] [DecidableEq D] (e : D → ZMod 2) (pT pE δ β : ℝ)
    (hpT : 0 ≤ pT) (hpE : 0 ≤ pE) (hsum : pT + pE ≤ 1) (hβ : 0 < β) :
    ∑ ℓ : D → Label,
        (if (labelErrors e ℓ .inT : ℝ) < δ * pT * Fintype.card D ∧
            ¬ ((labelErrors e ℓ .inE : ℝ) < (δ + β) * pE * Fintype.card D)
          then labellingProb pT pE ℓ else 0) ≤
      fictiveMu δ pT pE β (Fintype.card D) := by
  let n : ℝ := Fintype.card D
  let s : ℝ := (Finset.univ.filter fun i => e i ≠ 0).card
  let w := labelProb pT pE
  have hw (j : Label) : 0 ≤ w j := by
    cases j <;> simp only [w, labelProb] <;> linarith
  have hs : ∑ j, w j = 1 := by
    change (∑ j ∈ ({Label.inT, .inE, .discarded} : Finset Label), w j) = 1
    simp [w, labelProb]
  let A := fun ℓ : D → Label =>
    (labelErrors e ℓ .inT : ℝ) < δ*pT*n ∧ ¬ ((labelErrors e ℓ .inE : ℝ) < (δ+β)*pE*n)
  change (∑ ℓ, if A ℓ then ∏ i, w (ℓ i) else 0) ≤ _
  have hn : 0 ≤ n := by unfold n; positivity
  by_cases hd : 0 < δ
  · have ha : 0 < 2*δ+β := by positivity
    have finish (p : ℝ) (hmin : min (pT^2) (pE^2) ≤ p^2) :
        Real.exp (-β^2*p^2/(2*δ+β)*n) ≤ fictiveMu δ pT pE β (Fintype.card D) := by
      apply Real.exp_le_exp.mpr
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hmin
          (neg_nonpos.mpr (sq_nonneg _))) ha.le) hn) (by positivity)
    by_cases big : (2*δ+β)*n/2 ≤ s
    · let u := 4*β*pT/(2*δ+β)
      have hu : 0 ≤ u := by unfold u; positivity
      have hu' : u ≤ 8*pT := by
        apply (div_le_iff₀ ha).mpr
        nlinarith [mul_nonneg hpT hd.le, mul_nonneg hpT hβ.le]
      have hc : (-u)^2/8 + -u*pT ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hu' hu]
      refine (tailBound e w hw hs .inT (-u) (-u*(δ*pT*n-s*pT)) A ?_).trans
        ((Real.exp_le_exp.mpr (exponentBound δ β pT n s (-u) δ ha
          (.inl ⟨rfl,rfl⟩) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr big) hc))).trans
          (finish pT (min_le_left _ _)))
      intro ℓ h
      exact mul_le_mul_of_nonpos_left (sub_le_sub h.1.le le_rfl) (neg_nonpos.mpr hu)
    · let u := 4*β*pE/(2*δ+β)
      have hu : 0 ≤ u := by unfold u; positivity
      have hc : 0 ≤ u^2/8 + u*pE := by positivity
      refine (tailBound e w hw hs .inE u (u*((δ+β)*pE*n-s*pE)) A ?_).trans
        ((Real.exp_le_exp.mpr (exponentBound δ β pE n s u (δ+β) ha
          (.inr ⟨rfl,rfl⟩) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge big)) hc))).trans
          (finish pE (min_le_right _ _)))
      intro ℓ h
      exact mul_le_mul_of_nonneg_left (sub_le_sub (le_of_not_gt h.2) le_rfl) hu
  · have hno (ℓ : D → Label) : ¬ A ℓ := by
      intro h
      exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) hpT) hn).trans
          (Nat.cast_nonneg _))) h.1
    simp only [if_neg (hno _), Finset.sum_const_zero]
    exact (Real.exp_pos _).le
