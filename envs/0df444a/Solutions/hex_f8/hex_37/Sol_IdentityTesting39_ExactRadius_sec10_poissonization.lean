-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec10_poissonization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:14.082796+00:00
-- url     : https://prove2.me/submissions/faa73e5d-29d4-410b-a0a5-88ac93567fb2

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace S10P
lemma poisson_zero_eq_dirac : poissonMeasure 0 = Measure.dirac 0 := by
  ext s hs
  rw [poissonMeasure, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, NNReal.coe_zero, neg_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp [Measure.dirac_apply' _ hs]
  · intro k hk
    simp [zero_pow hk]

lemma hasLaw_sum_poisson {ι : Type*} [Fintype ι] (lam : ι → ℝ≥0) (s : Finset ι) :
    HasLaw (fun X : ι → ℕ => ∑ i ∈ s, X i) (poissonMeasure (∑ i ∈ s, lam i))
      (Measure.pi fun i => poissonMeasure (lam i)) := by
  classical
  have hind : iIndepFun (fun i (X : ι → ℕ) => X i) (Measure.pi fun i => poissonMeasure (lam i)) :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [poisson_zero_eq_dirac]
    exact ⟨by fun_prop, by simp⟩
  | insert a s ha ih =>
    have hia : IndepFun (∑ j ∈ s, fun (X : ι → ℕ) => X j) (fun X => X a)
        (Measure.pi fun i => poissonMeasure (lam i)) :=
      hind.indepFun_finsetSum_of_notMem (fun _ => measurable_pi_apply _) ha
    have hla : HasLaw (fun X : ι → ℕ => X a) (poissonMeasure (lam a))
        (Measure.pi fun i => poissonMeasure (lam i)) :=
      ⟨(measurable_pi_apply a).aemeasurable, (measurePreserving_eval _ a).map_eq⟩
    have ih' : HasLaw (∑ j ∈ s, fun (X : ι → ℕ) => X j) (poissonMeasure (∑ i ∈ s, lam i))
        (Measure.pi fun i => poissonMeasure (lam i)) := by
      convert ih using 1; ext X; simp
    have := hia.hasLaw_add_poissonMeasure ih' hla
    rw [Finset.sum_insert ha, add_comm]
    convert this using 1
    ext X; simp [Finset.sum_insert ha, add_comm]

lemma map_sum_pi_poisson {ι : Type*} [Fintype ι] (lam : ι → ℝ≥0) :
    (Measure.pi fun i => poissonMeasure (lam i)).map (fun X : ι → ℕ => ∑ i, X i) =
      poissonMeasure (∑ i, lam i) :=
  (hasLaw_sum_poisson lam Finset.univ).map_eq

/-- number of sample positions carrying label `i`. -/
def cnt {ι : Type*} [DecidableEq ι] {M : ℕ} (y : Fin M → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => y j = i).card

lemma cnt_cons {ι : Type*} [DecidableEq ι] {M : ℕ} (a : ι) (y : Fin M → ι) (i : ι) :
    cnt (Fin.cons a y : Fin (M+1) → ι) i = cnt y i + if a = i then 1 else 0 := by
  unfold cnt
  rw [Fin.card_filter_univ_succ']
  simp [add_comm]

lemma sum_cnt {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (y : Fin M → ι) :
    ∑ i, cnt y i = M := by
  unfold cnt
  have := (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := y) (fun j _ => Finset.mem_univ (y j)))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

lemma sum_prod_descFactorial {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → ℕ) :
    ∀ M : ℕ, ∑ y : Fin M → ι, ∏ i, (X i).descFactorial (cnt y i) =
      (∑ i, X i).descFactorial M
  | 0 => by simp [cnt]
  | M+1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (M+1) => ι)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    change ∑ y : Fin M → ι, ∑ a : ι, ∏ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → ι) i) = _
    have key : ∀ y : Fin M → ι, ∑ a, ∏ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → ι) i)
        = (∏ i, (X i).descFactorial (cnt y i)) * ((∑ i, X i) - M) := by
      intro y
      have h1 : ∀ a, ∏ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → ι) i) =
          (X a - cnt y a) * ∏ i, (X i).descFactorial (cnt y i) := by
        intro a
        have : ∀ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → ι) i) =
            (if a = i then X a - cnt y a else 1) * (X i).descFactorial (cnt y i) := by
          intro i
          rw [cnt_cons]
          split_ifs with h
          · subst h; rw [Nat.descFactorial_succ]
          · simp
        simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]
      simp_rw [h1, ← Finset.sum_mul]
      rw [mul_comm]
      by_cases hP : ∏ i, (X i).descFactorial (cnt y i) = 0
      · simp [hP]
      · congr 1
        have hle : ∀ i, cnt y i ≤ X i := by
          intro i
          by_contra h
          apply hP
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_not_ge h))
        have hs := sum_cnt y
        conv_rhs => rw [← hs]
        exact (Nat.sub_eq_of_eq_add (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hle i)).symm)).symm
    simp_rw [key, ← Finset.sum_mul, sum_prod_descFactorial X M, Nat.descFactorial_succ]
    ring

lemma poisson_desc_shift (lam : ℝ≥0) (c y : ℕ) :
    ((y + c).descFactorial c : ℝ≥0∞) * poissonMeasure lam {y + c} =
      (lam : ℝ≥0∞) ^ c * poissonMeasure lam {y} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  have hfac : ((y + c)! : ℝ) = (y ! : ℝ) * ((y + c).descFactorial c : ℝ) := by
    have := Nat.factorial_mul_descFactorial (n := y + c) (k := c) (by omega)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this.symm
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hfac, pow_add]
  have h1 : (y ! : ℝ) ≠ 0 := by positivity
  have h2 : ((y + c).descFactorial c : ℝ) ≠ 0 := by
    have : 0 < (y + c).descFactorial c := Nat.descFactorial_pos.2 (by omega)
    exact_mod_cast this.ne'
  field_simp

lemma lintegral_desc_shift {ι : Type*} [Fintype ι] (lam : ι → ℝ≥0) (c : ι → ℕ)
    (Φ : (ι → ℕ) → ℝ≥0∞) :
    ∫⁻ X, (∏ i, ((X i).descFactorial (c i) : ℝ≥0∞)) * Φ X
        ∂(Measure.pi fun i => poissonMeasure (lam i)) =
      (∏ i, (lam i : ℝ≥0∞) ^ (c i)) *
        ∫⁻ Y, Φ (Y + c) ∂(Measure.pi fun i => poissonMeasure (lam i)) := by
  rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left]
  simp only [Measure.pi_singleton]
  have hinj : Function.Injective (fun Y : ι → ℕ => Y + c) := fun a b h => by
    simpa using h
  rw [← hinj.tsum_eq]
  · congr 1; ext Y
    simp only [Pi.add_apply]
    calc (∏ i, ((Y i + c i).descFactorial (c i) : ℝ≥0∞)) * Φ (Y + c) *
          ∏ i, poissonMeasure (lam i) {Y i + c i}
        = Φ (Y + c) * ∏ i, (((Y i + c i).descFactorial (c i) : ℝ≥0∞) *
            poissonMeasure (lam i) {Y i + c i}) := by rw [Finset.prod_mul_distrib]; ring
      _ = Φ (Y + c) * ∏ i, ((lam i : ℝ≥0∞) ^ c i * poissonMeasure (lam i) {Y i}) := by
          simp_rw [poisson_desc_shift]
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  · intro X hX
    have hX' : (∏ i, ((X i).descFactorial (c i) : ℝ≥0∞)) ≠ 0 := by
      intro h; apply hX; simp only [h, zero_mul]
    have hle : ∀ i, c i ≤ X i := by
      intro i; by_contra h
      apply hX'
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_not_ge h)]
    exact ⟨X - c, by ext i; simp [Nat.sub_add_cancel (hle i)]⟩

end S10P

open IdentityTesting39.ExactRadius S10P

theorem solution {ι : Type} [Fintype ι] (M : ℕ) (F : (Fin M → ι) → ℝ)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ G : (ι → ℕ) → ℝ, (∀ X, G X ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (n : ℝ) (p : ι → ℝ), 0 ≤ n → ProbabilityVector p →
        ∫ X, G X ∂poissonExperiment n p =
          (poissonMeasure (Real.toNNReal n) {k | M ≤ k}).toReal * sampleExpectation p M F := by
  classical
  -- numerator and normaliser
  let D : (ι → ℕ) → (Fin M → ι) → ℕ := fun X y => ∏ i, (X i).descFactorial (cnt y i)
  have hD : ∀ X, ∑ y, D X y = (∑ i, X i).descFactorial M := fun X => sum_prod_descFactorial X M
  let G : (ι → ℕ) → ℝ := fun X =>
    (∑ y, F y * (D X y : ℝ)) / ((∑ i, X i).descFactorial M : ℝ)
  have hnum_le : ∀ X, (∑ y, F y * (D X y : ℝ)) ≤ ((∑ i, X i).descFactorial M : ℝ) := by
    intro X
    calc (∑ y, F y * (D X y : ℝ)) ≤ ∑ y, (D X y : ℝ) :=
          Finset.sum_le_sum fun y _ => by
            have := (hF y).2; have h0 : (0:ℝ) ≤ D X y := by positivity
            nlinarith
      _ = _ := by rw [← hD X]; push_cast; rfl
  have hnum_nn : ∀ X, 0 ≤ (∑ y, F y * (D X y : ℝ)) := fun X =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hF y).1 (by positivity)
  refine ⟨G, fun X => ⟨div_nonneg (hnum_nn X) (by positivity),
    div_le_one_of_le₀ (hnum_le X) (by positivity)⟩, ?_⟩
  intro n p hn hp
  set lam : ι → ℝ≥0 := fun i => Real.toNNReal (n * p i) with hlam
  set P := Measure.pi fun i => poissonMeasure (lam i) with hP
  have hPE : poissonExperiment n p = P := rfl
  let ψ : ℕ → ℝ≥0∞ := fun k => ((k.descFactorial M : ℕ) : ℝ≥0∞)⁻¹
  -- ofReal of G
  have hofReal : ∀ X, ENNReal.ofReal (G X) =
      ∑ y, ENNReal.ofReal (F y) * ((∏ i, ((X i).descFactorial (cnt y i) : ℝ≥0∞)) * ψ (∑ i, X i)) := by
    intro X
    by_cases h0 : (∑ i, X i).descFactorial M = 0
    · have hall : ∀ y, D X y = 0 := by
        intro y
        have := hD X; rw [h0] at this
        exact (Finset.sum_eq_zero_iff.1 this) y (Finset.mem_univ y)
      have hG0 : G X = 0 := by simp [G, h0]
      rw [hG0, ENNReal.ofReal_zero]
      symm; refine Finset.sum_eq_zero fun y _ => ?_
      have : (∏ i, ((X i).descFactorial (cnt y i) : ℝ≥0∞)) = 0 := by
        have := hall y; simp only [D] at this; exact_mod_cast this
      rw [this]; simp
    · have hpos : (0:ℝ) < ((∑ i, X i).descFactorial M : ℝ) := by positivity
      simp only [G]
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_sum_of_nonneg
        (fun y _ => mul_nonneg (hF y).1 (by positivity)), div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ENNReal.ofReal_mul (hF y).1, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      simp only [D, ψ]; push_cast; ring
  have hmeas : ∀ f : (ι → ℕ) → ℝ≥0∞, Measurable f := fun f => measurable_of_countable f
  -- the shift computation
  have hsumc : ∀ (y : Fin M → ι) (Y : ι → ℕ), ∑ i, (Y + fun i => cnt y i) i = ∑ i, Y i + M := by
    intro y Y; simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, sum_cnt]
  set K₀ := ∫⁻ Y, ψ (∑ i, Y i + M) ∂P with hK₀
  have hW : ∀ y : Fin M → ι, ∫⁻ X, (∏ i, ((X i).descFactorial (cnt y i) : ℝ≥0∞)) * ψ (∑ i, X i) ∂P
      = (∏ j, (lam (y j) : ℝ≥0∞)) * K₀ := by
    intro y
    rw [hP, lintegral_desc_shift lam (fun i => cnt y i) (fun X => ψ (∑ i, X i))]
    simp_rw [hsumc y]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ) (g := y)
      (fun _ _ => Finset.mem_univ _) (fun i => (lam i : ℝ≥0∞))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_const]; rfl
  have hint : ∫⁻ X, ENNReal.ofReal (G X) ∂P =
      ∑ y, ENNReal.ofReal (F y) * ((∏ j, (lam (y j) : ℝ≥0∞)) * K₀) := by
    simp_rw [hofReal]
    rw [lintegral_finsetSum _ (fun y _ => hmeas _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lintegral_const_mul _ (hmeas _), hW]
  -- lambda bookkeeping
  have hlamE : ∀ i, (lam i : ℝ≥0∞) = ENNReal.ofReal n * ENNReal.ofReal (p i) := by
    intro i
    rw [← ENNReal.ofReal_mul hn]
    rfl
  have hsumlam : ∑ i, lam i = Real.toNNReal n := by
    rw [hlam, ← Real.toNNReal_sum_of_nonneg (fun i _ => mul_nonneg hn (hp.1 i)),
      ← Finset.mul_sum, hp.2, mul_one]
  -- normalisation constant
  have hnorm : ENNReal.ofReal n ^ M * K₀ = poissonMeasure (Real.toNNReal n) {k | M ≤ k} := by
    have h1 : ∑ y : Fin M → ι, ∫⁻ X, (∏ i, ((X i).descFactorial (cnt y i) : ℝ≥0∞)) *
        ψ (∑ i, X i) ∂P = ∫⁻ X, Set.indicator {X : ι → ℕ | M ≤ ∑ i, X i} 1 X ∂P := by
      rw [← lintegral_finsetSum _ (fun y _ => hmeas _)]
      congr 1; ext X
      rw [← Finset.sum_mul]
      have : ∑ y : Fin M → ι, (∏ i, ((X i).descFactorial (cnt y i) : ℝ≥0∞)) =
          (((∑ i, X i).descFactorial M : ℕ) : ℝ≥0∞) := by
        rw [← hD X]; push_cast; simp only [D]; push_cast; rfl
      rw [this]
      by_cases hM : M ≤ ∑ i, X i
      · have hne : (((∑ i, X i).descFactorial M : ℕ) : ℝ≥0∞) ≠ 0 := by
          have : 0 < (∑ i, X i).descFactorial M := Nat.descFactorial_pos.2 hM
          exact_mod_cast this.ne'
        rw [ENNReal.mul_inv_cancel hne (by simp)]
        simp [hM]
      · have h0 : (∑ i, X i).descFactorial M = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_not_ge hM)
        simp [h0, hM]
    rw [lintegral_indicator_one ((Set.to_countable _).measurableSet)] at h1
    simp_rw [hW] at h1
    rw [← Finset.sum_mul] at h1
    have h2 : ∑ y : Fin M → ι, ∏ j, (lam (y j) : ℝ≥0∞) = ENNReal.ofReal n ^ M := by
      rw [← Fintype.sum_pow (fun i => (lam i : ℝ≥0∞))]
      have : ∑ i, (lam i : ℝ≥0∞) = ENNReal.ofReal n := by
        rw [← ENNReal.coe_finset_sum, hsumlam]; rfl
      rw [this]
    rw [h2] at h1
    rw [h1]
    have h3 : P {X : ι → ℕ | M ≤ ∑ i, X i} =
        (P.map (fun X : ι → ℕ => ∑ i, X i)) {k | M ≤ k} := by
      rw [Measure.map_apply (measurable_of_countable _) ((Set.to_countable _).measurableSet)]; rfl
    rw [h3, hP, map_sum_pi_poisson, hsumlam]
  -- conclude
  have hGnn : ∀ X, 0 ≤ G X := fun X => div_nonneg (hnum_nn X) (by positivity)
  rw [hPE, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hGnn)
    (measurable_of_countable G).aestronglyMeasurable, hint]
  have hfinal : ∑ y, ENNReal.ofReal (F y) * ((∏ j, (lam (y j) : ℝ≥0∞)) * K₀) =
      poissonMeasure (Real.toNNReal n) {k | M ≤ k} * ENNReal.ofReal (sampleExpectation p M F) := by
    rw [← hnorm, sampleExpectation, ENNReal.ofReal_sum_of_nonneg
      (fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => hp.1 _) (hF x).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => hp.1 _),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => hp.1 _)]
    simp_rw [hlamE]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hfinal, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  rw [sampleExpectation]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => hp.1 _) (hF x).1
