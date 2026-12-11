-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P01.samplingTailS14
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:39:17.384963+00:00
-- url     : https://prove2.me/submissions/9ecdadee-ffd7-4446-9839-7ce790d9e764

import Definitions.hex_e8.hex_ec.Def_QAlgorithms_Papers_Independent_Intakethird100_P01

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

private def populationMean {α : Type*} (f : α → ℝ) (s : Finset α) : ℝ :=
  (∑ x ∈ s, f x) / s.card

private lemma uniformIntegral {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) :
    ∫ x, g x ∂(PMF.uniformOfFinset s hs).toMeasure = populationMean g s := by
  rw [PMF.integral_eq_sum, populationMean, div_eq_mul_inv, Finset.sum_mul]
  calc
    _ = ∑ x, if x ∈ s then g x * (s.card : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ s <;> simp [PMF.uniformOfFinset_apply, hx, smul_eq_mul, mul_comm]
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma deleteMoment {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (m : ℕ) (hs : s.card = m + 1) (hm : 0 < m)
    (f : α → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (∑ x ∈ s, Real.exp (t * (populationMean f s - populationMean f (s.erase x)))) /
      s.card ≤ Real.exp (t ^ 2 / (8 * (m : ℝ) ^ 2)) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let p := PMF.uniformOfFinset s hne
  have hmean : ∫ x, f x ∂p.toMeasure = populationMean f s := uniformIntegral s hne f
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) (X := f)
    (Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall hf)).mgf_le (t / m)
  rw [mgf, hmean, uniformIntegral s hne] at h
  norm_num at h
  rw [← show ((1 / 4 : ℝ) * (t / (m : ℝ)) ^ 2 / 2) =
      t ^ 2 / (8 * (m : ℝ) ^ 2) by ring]
  refine le_trans (le_of_eq ?_) h
  unfold populationMean at *
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  have hc : (s.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hs]; omega
  have hsum := Finset.sum_erase_add s f hx
  rw [hc, hs, Nat.cast_add, Nat.cast_one]
  rw [← sub_eq_of_eq_add hsum.symm]
  field_simp
  ring

private lemma sum_delete_subsets {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) (g : Finset α → ℝ) :
    ∑ x ∈ s, ∑ u ∈ (s.erase x).powersetCard k, g u =
      ((s.card - k : ℕ) : ℝ) * ∑ u ∈ s.powersetCard k, g u := by
  have hfilter (x : α) : (s.erase x).powersetCard k =
      (s.powersetCard k).filter (fun u => x ∉ u) := by
    ext u
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hsub, hc⟩
      exact ⟨⟨hsub.trans (Finset.erase_subset _ _), hc⟩,
        fun hx => Finset.notMem_erase x s (hsub hx)⟩
    · rintro ⟨⟨hsub, hc⟩, hx⟩
      exact ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hy), hsub hy⟩, hc⟩
  simp_rw [hfilter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' := Finset.mem_powersetCard.mp hu
  rw [← Finset.sum_filter]
  have hsd : s.filter (fun x => x ∉ u) = s \ u := by ext; simp
  simp [hsd, Finset.card_sdiff_of_subset hu'.1, hu'.2, nsmul_eq_mul]

private def varianceBound (k m : ℕ) : ℝ :=
  ((k : ℝ) + 1) / k * (1 / (k : ℝ) - 1 / (m : ℝ))

private lemma variance_step (k m : ℕ) (hk : 0 < k) (hkm : k ≤ m) :
    varianceBound k m + 1 / (m : ℝ) ^ 2 ≤ varianceBound k (m + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk hkm)
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have h : 1 / (m : ℝ)^2 ≤ (((k : ℝ) + 1) / k) / ((m : ℝ) * ((m : ℝ) + 1)) := by
    apply (le_div_iff₀ (show 0 < (m : ℝ) * ((m : ℝ) + 1) by positivity)).2
    apply (le_div_iff₀ hk').2
    apply (le_of_sub_nonpos ?_)
    calc
      _ = ((k : ℝ) - m) / m := by field_simp; ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hkm') hm'.le
  unfold varianceBound
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((k : ℝ) + 1) / k * (1 / (k : ℝ) - 1 / (m : ℝ)) +
        (((k : ℝ) + 1) / k) / ((m : ℝ) * ((m : ℝ) + 1)) := add_le_add_right h _
    _ = _ := by field_simp; ring

/-- Uniform deletion preserves the uniform law on the final subsets. Bounding each
one-step change in the remaining population mean gives the finite-population correction. -/
private lemma subsetMoment {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (hk : 0 < k) (t : ℝ)
    (m : ℕ) (s : Finset α) (hs : s.card = m) (hkm : k ≤ m) :
    ∑ u ∈ s.powersetCard k, Real.exp (t * (populationMean f s - populationMean f u)) ≤
      (m.choose k : ℝ) * Real.exp (t ^ 2 * varianceBound k m / 8) := by
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    by_cases h : k = m + 1
    · have hkcard : k = s.card := h.trans hs.symm
      rw [hkcard, Finset.powersetCard_self, Finset.sum_singleton, hs]
      simp [varianceBound]
    have hkm' : k ≤ m := by omega
    have hm : 0 < m := by omega
    let g : Finset α → ℝ := fun u => Real.exp (t * (populationMean f s - populationMean f u))
    let d : α → ℝ := fun x => Real.exp (t * (populationMean f s - populationMean f (s.erase x)))
    let A := Real.exp (t ^ 2 * varianceBound k m / 8)
    let B := Real.exp (t ^ 2 / (8 * (m : ℝ) ^ 2))
    have hd : ∑ x ∈ s, d x ≤ (s.card : ℝ) * B := by
      simpa [mul_comm (s.card : ℝ) B] using
        (div_le_iff₀ (by exact_mod_cast (show 0 < s.card by omega))).1
          (deleteMoment s m hs hm f hf t)
    have hA : 0 ≤ (m.choose k : ℝ) * A := by unfold A; positivity
    have hsum : ((s.card - k : ℕ) : ℝ) * (∑ u ∈ s.powersetCard k, g u) ≤
        (m.choose k : ℝ) * A * ((s.card : ℝ) * B) := by
      rw [← sum_delete_subsets]
      calc
        _ ≤ ∑ x ∈ s, ((m.choose k : ℝ) * A) * d x := by
          apply Finset.sum_le_sum
          intro x hx
          have hcard : (s.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hs]; omega
          calc
            _ = d x * ∑ u ∈ (s.erase x).powersetCard k,
                Real.exp (t * (populationMean f (s.erase x) - populationMean f u)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro u _
              unfold g d
              rw [← Real.exp_add]
              congr 1
              ring
            _ ≤ _ := by
              rw [mul_comm (((m.choose k : ℝ) * A))]
              gcongr
              exact ih (s.erase x) hcard hkm'
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hd hA
    have hcoeff : (m.choose k : ℝ) * (s.card : ℝ) =
        ((s.card - k : ℕ) : ℝ) * ((m + 1).choose k : ℝ) := by
      rw [hs, mul_comm (((m + 1 - k : ℕ) : ℝ))]
      exact_mod_cast Nat.choose_mul_succ_eq m k
    have hAB : A * B ≤ Real.exp (t ^ 2 * varianceBound k (m + 1) / 8) := by
      dsimp [A, B]
      rw [← Real.exp_add, Real.exp_le_exp]
      calc
        _ = t ^ 2 * (varianceBound k m + 1 / (m : ℝ) ^ 2) / 8 := by ring
        _ ≤ _ := by gcongr; exact variance_step k m hk hkm'
    change ∑ u ∈ s.powersetCard k, g u ≤ _
    apply (mul_le_mul_iff_right₀ (show 0 < ((s.card - k : ℕ) : ℝ) by
      exact_mod_cast (show 0 < s.card - k by omega))).mp
    calc
      _ ≤ (m.choose k : ℝ) * A * ((s.card : ℝ) * B) := hsum
      _ = (((s.card - k : ℕ) : ℝ) * ((m + 1).choose k : ℝ)) * (A * B) := by
        rw [← hcoeff]; ring
      _ ≤ _ := by rw [mul_assoc]; gcongr

open QAlgorithms.Papers.Independent.Intakethird100.P01

private lemma fixedStrings (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (z : StringPair (n + k)) (mu : ℝ) (hmu : 0 ≤ mu) :
    ∑ u : Sample n k, (if complementErrorFraction (z, u) ≥ sampleError (z, u) + mu
        then (1 : ℝ) else 0) ≤
      (Fintype.card (Sample n k) : ℝ) * samplingFailureParameter n k mu ^ 2 := by
  classical
  let f : Fin (n + k) → ℝ := fun x => if z.1 x ≠ z.2 x then 1 else 0
  let s : Finset (Fin (n + k)) := Finset.univ
  let δ : ℝ := (n : ℝ) / ((n : ℝ) + k) * mu
  let V := varianceBound k (n + k)
  let t := 4 * δ / V
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : 0 < (n : ℝ) + k := by positivity
  have hVeq : V = (n : ℝ) * ((k : ℝ) + 1) / (((n : ℝ) + k) * (k : ℝ)^2) := by
    dsimp [V, varianceBound]
    rw [Nat.cast_add]
    field_simp
    ring
  have hV : 0 < V := by rw [hVeq]; positivity
  have ht : 0 ≤ t := by dsimp [t, δ]; positivity
  have hsum (v : Finset (Fin (n + k))) :
      ∑ x ∈ v, f x = ((v.filter (fun x => z.1 x ≠ z.2 x)).card : ℝ) := by
    exact Finset.sum_boole (fun x => z.1 x ≠ z.2 x) v
  have hdeviation (u : Sample n k)
      (hu : complementErrorFraction (z, u) ≥ sampleError (z, u) + mu) :
      δ ≤ populationMean f s - populationMean f u.val := by
    have heq : populationMean f s - populationMean f u.val =
        ((n : ℝ) / ((n : ℝ) + k)) * (complementErrorFraction (z, u) - sampleError (z, u)) := by
      have hsplit := Finset.sum_add_sum_compl u.val f
      change _ = ∑ x ∈ s, f x at hsplit
      unfold populationMean sampleError complementErrorFraction
      rw [← hsplit, hsum, hsum, u.property]
      simp only [s, Finset.card_univ, Fintype.card_fin, Nat.cast_add]
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs : s.card = n + k := by simp [s]
  let e : Sample n k ≃ ↥(s.powersetCard k) :=
    Equiv.subtypeEquivRight (fun v => by simp [s, Finset.mem_powersetCard])
  have hc : Fintype.card (Sample n k) = (n + k).choose k := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, hs]
  have hexp : Real.exp (t ^ 2 * V / 8 - t * δ) = samplingFailureParameter n k mu ^ 2 := by
    rw [samplingFailureParameter, ← Real.exp_nat_mul]
    push_cast
    congr 1
    dsimp [t, δ]
    rw [hVeq]
    field_simp
    ring
  calc
    _ ≤ ∑ u : Sample n k, Real.exp (t * (populationMean f s - populationMean f u.val)) *
        Real.exp (-t * δ) := by
      apply Finset.sum_le_sum
      intro u _
      split_ifs with hu
      · rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hdeviation u hu) ht])
      · positivity
    _ ≤ _ := by
      have hfactor : Real.exp (t ^ 2 * V / 8 - t * δ) =
          Real.exp (t ^ 2 * V / 8) * Real.exp (-t * δ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← Finset.sum_mul, ← hexp, hc, hfactor,
        ← mul_assoc ((n + k).choose k : ℝ) (Real.exp (t ^ 2 * V / 8))]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        _ = ∑ u ∈ s.powersetCard k, Real.exp (t * (populationMean f s - populationMean f u)) := by
          conv_rhs => rw [← Finset.sum_coe_sort]
          exact Fintype.sum_equiv e
            (fun u => Real.exp (t * (populationMean f s - populationMean f u.val)))
            (fun u => Real.exp (t * (populationMean f s - populationMean f u.val)))
            (fun _ => rfl)
        _ ≤ _ := subsetMoment f (fun x => by by_cases hx : z.1 x = z.2 x <;> simp [f, hx])
          k hk t (n + k) s hs (by omega)

set_option maxHeartbeats 800000 in
theorem solution (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (P : StringPair (n + k) → ℝ) (hP : ∀ z, 0 ≤ P z) (hPsum : ∑ z, P z = 1)
    (Q : ℝ) (_hQ0 : 0 ≤ Q) (_hQ1 : Q ≤ 1) (hpass : 0 < passProbability P Q)
    (mu : ℝ) (hmu : 0 ≤ mu) :
    probabilityGivenPass P Q (fun w => complementErrorFraction w ≥ sampleError w + mu) ≤
      (samplingFailureParameter n k mu) ^ 2 / passProbability P Q := by
  classical
  unfold probabilityGivenPass
  apply div_le_div_of_nonneg_right _ hpass.le
  unfold subsetEventProbability
  rw [Fintype.sum_prod_type]
  let D : ℝ := Fintype.card (Sample n k)
  have hD : 0 < D := by
    have hs' : ((Finset.univ : Finset (Fin (n + k))).powersetCard k).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simp)
    obtain ⟨s, hs⟩ := hs'
    let : Nonempty (Sample n k) := ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩⟩
    dsimp [D]
    exact_mod_cast Fintype.card_pos (α := Sample n k)
  calc
    _ ≤ ∑ z, P z * samplingFailureParameter n k mu ^ 2 := by
      apply Finset.sum_le_sum
      intro z _
      calc
        _ ≤ ∑ u : Sample n k, (P z / D) *
            (if complementErrorFraction (z, u) ≥ sampleError (z, u) + mu then 1 else 0) := by
          apply Finset.sum_le_sum
          intro u _
          by_cases ht : complementErrorFraction (z, u) ≥ sampleError (z, u) + mu
          · by_cases hp : sampleError (z, u) ≤ Q
            · simp [ht, hp, samplingWeight, D]
            · simp only [hp, false_and, if_false, ht, if_true, mul_one]
              exact div_nonneg (hP z) hD.le
          · simp [ht]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          calc
            _ ≤ (P z / D) * (D * samplingFailureParameter n k mu ^ 2) :=
              mul_le_mul_of_nonneg_left (fixedStrings n k hn hk z mu hmu) (div_nonneg (hP z) hD.le)
            _ = _ := by field_simp
    _ = _ := by rw [← Finset.sum_mul, hPsum, one_mul]
