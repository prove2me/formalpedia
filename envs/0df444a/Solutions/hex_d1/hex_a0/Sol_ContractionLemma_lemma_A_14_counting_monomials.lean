-- Prove2me | solution 1 for ContractionLemma.lemma_A_14_counting_monomials
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:10:48.293126+00:00
-- url     : https://prove2.me/submissions/191ac936-5704-48e8-ab63-4e41fd774cee

import Mathlib

open Real Finset

namespace A14Aux

lemma geom_term (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) :
    x ^ (m + 1) / (1 - x ^ (m + 1)) ≤ x / (1 - x) * (1 / ((m : ℝ) + 1)) := by
  have hxm : x ^ (m + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hgs : (∑ i ∈ range (m + 1), x ^ i) * (1 - x) = 1 - x ^ (m + 1) := by
    have := geom_sum_mul x (m + 1); linarith
  have hge : ((m : ℝ) + 1) * x ^ m ≤ ∑ i ∈ range (m + 1), x ^ i := by
    have : ∑ _i ∈ range (m + 1), x ^ m ≤ ∑ i ∈ range (m + 1), x ^ i := by
      apply sum_le_sum; intro i hi
      exact pow_le_pow_of_le_one hx0.le hx1.le (by simp at hi; omega)
    simpa [add_comm] using this
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - x ^ (m + 1) := by linarith
  rw [div_le_iff₀ h2, ← hgs]
  have : x / (1 - x) * (1 / ((m : ℝ) + 1)) * ((∑ i ∈ range (m + 1), x ^ i) * (1 - x))
      = x * (∑ i ∈ range (m + 1), x ^ i) / ((m : ℝ) + 1) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hge hx0.le, pow_pos hx0 m]

lemma log_sum_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∑ k ∈ Icc 1 n, -Real.log (1 - Real.exp (-t) ^ k) ≤ π ^ 2 / 6 / t := by
  set x := Real.exp (-t) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hxdef, Real.exp_lt_one_iff]; linarith
  have hS : HasSum (fun m : ℕ => ∑ k ∈ Icc 1 n, (x ^ k) ^ (m + 1) / (m + 1))
      (∑ k ∈ Icc 1 n, -Real.log (1 - x ^ k)) := by
    apply hasSum_sum; intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (pow_pos hx0 k)]; exact pow_lt_one₀ hx0.le hx1 (by omega)
  have hZ : HasSum (fun m : ℕ => x / (1 - x) * (1 / ((m : ℝ) + 1) ^ 2))
      (x / (1 - x) * (π ^ 2 / 6)) := by
    apply HasSum.mul_left
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hle := hasSum_le (fun m => ?_) hS hZ
  · calc _ ≤ x / (1 - x) * (π ^ 2 / 6) := hle
      _ ≤ 1 / t * (π ^ 2 / 6) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_div_iff₀ (by linarith) ht]
        have := Real.add_one_le_exp t
        have hex : Real.exp t * x = 1 := by rw [hxdef, ← Real.exp_add]; simp
        nlinarith
      _ = _ := by ring
  · -- termwise comparison
    have hgeom : ∑ k ∈ Icc 1 n, (x ^ (m + 1)) ^ k ≤ x ^ (m + 1) / (1 - x ^ (m + 1)) := by
      have hxm0 : 0 ≤ x ^ (m + 1) := by positivity
      have hxm1 : x ^ (m + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
      have := geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) hxm0 hxm1
      rwa [Ico_add_one_right_eq_Icc, pow_one] at this
    have heq : ∑ k ∈ Icc 1 n, (x ^ k) ^ (m + 1) / ((m : ℝ) + 1)
        = (∑ k ∈ Icc 1 n, (x ^ (m + 1)) ^ k) * (1 / ((m : ℝ) + 1)) := by
      rw [sum_mul]; apply sum_congr rfl; intro k _
      rw [← pow_mul, ← pow_mul, mul_comm k]; ring
    rw [heq]
    calc _ ≤ x ^ (m + 1) / (1 - x ^ (m + 1)) * (1 / ((m : ℝ) + 1)) := by
          gcongr
      _ ≤ x / (1 - x) * (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) := by
          gcongr; exact geom_term x hx0 hx1 m
      _ = _ := by field_simp


lemma neg_log_nonneg (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ -Real.log (1 - x ^ k) := by
  have : x ^ k < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have : 0 < x ^ k := pow_pos hx0 k
  have := Real.log_nonpos (x := 1 - x ^ k) (by linarith) (by linarith)
  linarith

lemma card_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℕ) (p' : ℕ)
    (hw : ∀ ξ ∈ S, 1 ≤ w ξ ∧ w ξ ≤ p') (B : ℕ) (hB : ∀ k, (S.filter (fun ξ => w ξ = k)).card ≤ B)
    (t : ℝ) (ht : 0 < t) :
    ((((Fintype.piFinset fun _ : S => range p').filter
        (fun f => ∑ ξ : S, w ξ * f ξ < p')).card : ℕ) : ℝ) ≤
      Real.exp (t * p' + B * (π ^ 2 / 6 / t)) := by
  set x := Real.exp (-t) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hxdef, Real.exp_lt_one_iff]; linarith
  have hwS : ∀ ξ : S, 1 ≤ w ξ := fun ξ => (hw ξ ξ.2).1
  have hxw : ∀ ξ : S, x ^ w ξ < 1 := fun ξ => pow_lt_one₀ hx0.le hx1 (by have := hwS ξ; omega)
  have hgroup : ∑ ξ : S, -Real.log (1 - x ^ w ξ) ≤
      B * ∑ k ∈ Icc 1 p', -Real.log (1 - x ^ k) := by
    rw [sum_coe_sort S (fun ξ => -Real.log (1 - x ^ w ξ)), sum_comp (fun k => -Real.log (1 - x ^ k)) w, mul_sum]
    calc _ ≤ ∑ k ∈ S.image w, (B : ℝ) * -Real.log (1 - x ^ k) := by
          apply sum_le_sum; intro k hk
          obtain ⟨ξ, hξ, rfl⟩ := mem_image.mp hk
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB _)
            (neg_log_nonneg x hx0 hx1 _ (hw ξ hξ).1)
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            obtain ⟨ξ, hξ, rfl⟩ := mem_image.mp hk
            exact mem_Icc.mpr (hw ξ hξ)
          · intro k hk _
            exact mul_nonneg (by positivity) (neg_log_nonneg x hx0 hx1 _ (mem_Icc.mp hk).1)
  calc _ = ∑ f ∈ (Fintype.piFinset fun _ : S => range p').filter
        (fun f => ∑ ξ : S, w ξ * f ξ < p'), (1 : ℝ) := by simp
    _ ≤ ∑ f ∈ (Fintype.piFinset fun _ : S => range p').filter
        (fun f => ∑ ξ : S, w ξ * f ξ < p'), Real.exp (t * p') * x ^ (∑ ξ : S, w ξ * f ξ) := by
          apply sum_le_sum; intro f hf
          have hlt := (mem_filter.mp hf).2
          rw [hxdef, ← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.one_le_exp
          have : ((∑ ξ : S, w ξ * f ξ : ℕ) : ℝ) ≤ p' := by exact_mod_cast hlt.le
          nlinarith
    _ ≤ ∑ f ∈ Fintype.piFinset fun _ : S => range p',
          Real.exp (t * p') * x ^ (∑ ξ : S, w ξ * f ξ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.exp (t * p') * ∏ ξ : S, ∑ b ∈ range p', x ^ (w ξ * b) := by
          rw [← mul_sum, prod_univ_sum]
          congr 1; apply sum_congr rfl; intro f _
          rw [prod_pow_eq_pow_sum]
    _ ≤ Real.exp (t * p') * ∏ ξ : S, 1 / (1 - x ^ w ξ) := by
          gcongr with ξ
          · have := geom_sum_Ico_le_of_lt_one (m := 0) (n := p') (pow_pos hx0 (w ξ)).le (hxw ξ)
            simp only [pow_zero, Nat.Ico_zero_eq_range] at this
            simpa [pow_mul] using this
    _ = Real.exp (t * p') * Real.exp (∑ ξ : S, -Real.log (1 - x ^ w ξ)) := by
          rw [Real.exp_sum]; congr 1; apply prod_congr rfl; intro ξ _
          rw [Real.exp_neg, Real.exp_log (by linarith [hxw ξ]), one_div]
    _ ≤ Real.exp (t * p') * Real.exp (B * (π ^ 2 / 6 / t)) := by
          gcongr
          exact hgroup.trans (mul_le_mul_of_nonneg_left (log_sum_le t ht p') (by positivity))
    _ = _ := by rw [← Real.exp_add]

end A14Aux

theorem solution {ι : Type*} (w : ι → ℕ) (hw : ∀ ξ, 1 ≤ w ξ) (B : ℕ)
    (hB : ∀ k : ℕ, {ξ | w ξ = k}.encard ≤ B) (p' : ℕ) (hp' : 1 ≤ p') :
    {β : ι →₀ ℕ | (β.sum fun ξ n => w ξ * n) < p'}.Finite ∧
      (({β : ι →₀ ℕ | (β.sum fun ξ n => w ξ * n) < p'}.ncard : ℕ) : ℝ) ≤
        Real.exp (3 * Real.sqrt ((B : ℝ) * p')) := by
  classical
  have hfinS : {ξ | w ξ < p'}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.range p').finite_toSet
      fun k _ => Set.finite_of_encard_le_coe (hB k)) ?_
    intro ξ h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    exact ⟨w ξ, h, rfl⟩
  set S := hfinS.toFinset with hSdef
  have hmemS : ∀ ξ, ξ ∈ S ↔ w ξ < p' := fun ξ => by simp [hSdef]
  set A := {β : ι →₀ ℕ | (β.sum fun ξ n => w ξ * n) < p'} with hAdef
  have hterm : ∀ β : ι →₀ ℕ, ∀ ξ, w ξ * β ξ ≤ β.sum fun ξ n => w ξ * n := by
    intro β ξ
    by_cases h : β ξ = 0
    · simp [h]
    · exact Finset.single_le_sum (f := fun i => w i * β i) (fun i _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h)
  have hsupp : ∀ β ∈ A, β.support ⊆ S := by
    intro β hβ ξ hξ
    rw [hmemS]
    have := hterm β ξ
    have h1 : 1 ≤ β ξ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hξ)
    simp only [hAdef, Set.mem_ofPred_eq] at hβ
    nlinarith
  have hval : ∀ β ∈ A, ∀ ξ, β ξ < p' := by
    intro β hβ ξ
    have := hterm β ξ
    have := hw ξ
    simp only [hAdef, Set.mem_ofPred_eq] at hβ
    nlinarith
  have hsum : ∀ β ∈ A, (β.sum fun ξ n => w ξ * n) = ∑ ξ : S, w ξ * β ξ := by
    intro β hβ
    rw [Finsupp.sum_of_support_subset β (hsupp β hβ) _ (fun _ _ => by simp)]
    exact (Finset.sum_coe_sort S (fun ξ => w ξ * β ξ)).symm
  let φ : (ι →₀ ℕ) → (S → ℕ) := fun β ξ => β ξ
  have hinj : Set.InjOn φ A := by
    intro β hβ γ hγ h
    ext ξ
    by_cases hξ : ξ ∈ S
    · exact congrFun h ⟨ξ, hξ⟩
    · have h1 : β ξ = 0 := Finsupp.notMem_support_iff.mp (fun h' => hξ (hsupp β hβ h'))
      have h2 : γ ξ = 0 := Finsupp.notMem_support_iff.mp (fun h' => hξ (hsupp γ hγ h'))
      rw [h1, h2]
  set T := (Fintype.piFinset fun _ : S => Finset.range p').filter
    (fun f => ∑ ξ : S, w ξ * f ξ < p') with hTdef
  have himg : φ '' A ⊆ ↑T := by
    rintro _ ⟨β, hβ, rfl⟩
    simp only [T, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ξ => hval β hβ ξ, ?_⟩
    rw [← hsum β hβ]; exact hβ
  have hfinA : A.Finite := Set.Finite.of_finite_image (T.finite_toSet.subset himg) hinj
  refine ⟨hfinA, ?_⟩
  have hcard : A.ncard ≤ T.card := by
    rw [← hinj.ncard_image, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg T.finite_toSet
  have hwS : ∀ ξ ∈ S, 1 ≤ w ξ ∧ w ξ ≤ p' := fun ξ hξ => ⟨hw ξ, ((hmemS ξ).mp hξ).le⟩
  have hBS : ∀ k, (S.filter (fun ξ => w ξ = k)).card ≤ B := by
    intro k
    have h1 : ((S.filter (fun ξ => w ξ = k) : Finset ι) : Set ι) ⊆ {ξ | w ξ = k} := by
      intro ξ hξ; simp at hξ; exact hξ.2
    have := (Set.encard_le_encard h1).trans (hB k)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hcardR : ((A.ncard : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
  refine hcardR.trans ?_
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · have hSe : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro ξ hξ
      have h1 := hBS (w ξ)
      have h2 : ξ ∈ S.filter (fun η => w η = w ξ) := by simp [hξ]
      have := Finset.card_pos.mpr ⟨ξ, h2⟩
      omega
    have hT1 : T.card ≤ 1 := by
      calc T.card ≤ (Fintype.piFinset fun _ : S => Finset.range p').card :=
            Finset.card_filter_le _ _
        _ = 1 := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hSe]
            simp
    rw [hB0]; simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero]
    exact_mod_cast hT1
  · have ha : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hBpos)
    have hb : 0 < Real.sqrt (p' : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp')
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
    have hb2 := Real.sq_sqrt (Nat.cast_nonneg p' : (0 : ℝ) ≤ p')
    set a := Real.sqrt (B : ℝ)
    set b := Real.sqrt (p' : ℝ)
    have ht : 0 < a / b := div_pos ha hb
    refine (A14Aux.card_bound S w p' hwS B hBS (a / b) ht).trans ?_
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul (Nat.cast_nonneg B)]
    have hpi : π ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have e1 : a / b * (p' : ℝ) = a * b := by rw [← hb2]; field_simp
    have e2 : (B : ℝ) * (π ^ 2 / 6 / (a / b)) = a * b * (π ^ 2 / 6) := by
      rw [← ha2]; field_simp
    rw [e1, e2]
    nlinarith [mul_pos ha hb]
