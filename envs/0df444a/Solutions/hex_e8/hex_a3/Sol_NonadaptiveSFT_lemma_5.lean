-- Prove2me | solution 1 for NonadaptiveSFT.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:26:39.249913+00:00
-- url     : https://prove2.me/submissions/85fa5e52-da26-4de4-970d-ddc9d7a9cc1c

import Mathlib
import Definitions.hex_14.hex_4f.Def_NonadaptiveSFT_Fourier

section
open MeasureTheory ProbabilityTheory

namespace NonadaptiveSFT.Dev.Lemma5

/-- the number of elements of the sorted list satisfying a predicate -/
lemma median_dev {r : ℕ} (hr : Odd r) (z : Fin r → ℝ) (c w : ℝ)
    (h : w ≤ |NonadaptiveSFT.median z - c|) :
    ∃ S : Finset (Fin r), S.card = (r + 1) / 2 ∧ ∀ i ∈ S, w ≤ |z i - c| := by
  classical
  obtain ⟨k, rfl⟩ := hr
  set L := (List.ofFn z).insertionSort (· ≤ ·) with hL
  have hperm : L.Perm (List.ofFn z) := List.perm_insertionSort _ _
  have hlen : L.length = 2 * k + 1 := by rw [hperm.length_eq]; simp
  have hpw : L.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  have hmed : NonadaptiveSFT.median z = L[k]'(by omega) := by
    unfold NonadaptiveSFT.median
    rw [hk, ← hL]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L.length by omega)]
  have cnt : ∀ (p : ℝ → Prop) [DecidablePred p],
      L.countP (fun a => decide (p a)) = (Finset.univ.filter fun i => p (z i)).card := by
    intro p _
    rw [hperm.countP_eq]
    have := Multiset.countP_map z Finset.univ.val (fun a => p a)
    rw [Fin.univ_val_map] at this
    rw [Multiset.coe_countP] at this
    rw [this]
    rfl
  have key1 : ∀ (p : ℝ → Prop) [DecidablePred p],
      (∀ j (hj : k ≤ j) (hj' : j < L.length), p (L[j])) →
      k + 1 ≤ (Finset.univ.filter fun i => p (z i)).card := by
    intro p _ hp
    rw [← cnt p]
    have h1 : (L.drop k).countP (fun a => decide (p a)) = (L.drop k).length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_drop]
      simpa using hp (k + j) (by omega) (by simp at hj; omega)
    have h2 := List.countP_append (p := fun a => decide (p a)) (l₁ := L.take k) (l₂ := L.drop k)
    rw [List.take_append_drop] at h2
    have : (L.drop k).length = k + 1 := by simp; omega
    omega
  have key2 : ∀ (p : ℝ → Prop) [DecidablePred p],
      (∀ j (hj' : j < L.length), j ≤ k → p (L[j])) →
      k + 1 ≤ (Finset.univ.filter fun i => p (z i)).card := by
    intro p _ hp
    rw [← cnt p]
    have h1 : (L.take (k + 1)).countP (fun a => decide (p a)) = (L.take (k + 1)).length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_take]
      simp at hj
      simpa using hp j (by omega) (by omega)
    have h2 := List.countP_append (p := fun a => decide (p a)) (l₁ := L.take (k + 1)) (l₂ := L.drop (k + 1))
    rw [List.take_append_drop] at h2
    have : (L.take (k + 1)).length = k + 1 := by simp; omega
    omega
  have hle : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt
  have hc : ∃ T : Finset (Fin (2 * k + 1)), k + 1 ≤ T.card ∧ ∀ i ∈ T, w ≤ |z i - c| := by
    rw [hmed] at h
    rcases le_abs.mp h with h | h
    · refine ⟨_, key1 (fun a => w ≤ |a - c|) ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
      intro j hj hj'
      have := hle k j (by omega) hj' hj
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨_, key2 (fun a => w ≤ |a - c|) ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
      intro j hj' hj
      have := hle j k hj' (by omega) hj
      refine le_trans ?_ (neg_le_abs _)
      linarith
  obtain ⟨T, hT, hT2⟩ := hc
  obtain ⟨S, hS, hS2⟩ := Finset.exists_subset_card_eq (s := T) (n := k + 1) hT
  refine ⟨S, ?_, fun i hi => hT2 i (hS hi)⟩
  rw [hS2]; omega


section general

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma union_bound {r : ℕ} (m : ℕ) (X : Set Ω) (U : Finset (Fin r) → Set Ω)
    (hX : X ⊆ ⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), U S) (c : ℝ)
    (hU : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), μ.real (U S) ≤ c) :
    μ.real X ≤ (r.choose m : ℝ) * c := by
  calc μ.real X ≤ μ.real (⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), U S) :=
        measureReal_mono hX (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), μ.real (U S) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), c := Finset.sum_le_sum hU
    _ = (r.choose m : ℝ) * c := by simp

lemma choose_le_four {m : ℕ} (hm : 1 ≤ m) : (2 * m - 1).choose m ≤ 4 ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 := Nat.choose_middle_le_pow n
  have h2 : (2 * (n + 1) - 1).choose (n + 1) = (2 * n + 1).choose n := by
    have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [this]
    have := Nat.choose_symm (n := 2 * n + 1) (k := n) (by omega)
    rw [← this]
    congr 1; omega
  simpa [h2] using h1

lemma final_ineq {r : ℕ} (hr : Odd r) (p : ℝ) (hp : 0 ≤ p) :
    (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ≤ 1 / 4 * (4 * p) ^ ((r + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hr
  have h := choose_le_four (m := k + 1) (by omega)
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [e1] at h
  rw [e2]
  have h' : ((2 * k + 1).choose (k + 1) : ℝ) ≤ 4 ^ k := by exact_mod_cast (by simpa using h)
  rw [mul_pow, pow_succ]
  have : (0:ℝ) ≤ p ^ (k + 1) := pow_nonneg hp _
  calc ((2 * k + 1).choose (k + 1) : ℝ) * p ^ (k + 1) ≤ 4 ^ k * p ^ (k + 1) := by gcongr
    _ = 1 / 4 * (4 ^ k * 4 * p ^ (k + 1)) := by ring

/-- independence of events measurable with respect to the sigma-algebras of disjoint groups -/
lemma group_inter {r v : ℕ} (ξ : Fin r × Fin v → Ω → ℂ) (hm : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ μ)
    (A : Fin r → Set Ω)
    (hA : ∀ i, MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance] (A i))
    (S : Finset (Fin r)) : μ (⋂ i ∈ S, A i) = ∏ i ∈ S, μ (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hI := indep_iSup_of_disjoint (μ := μ)
      (m := fun k => MeasurableSpace.comap (ξ k) inferInstance)
      (fun k => (hm k).comap_le) hind.iIndep
      (S := {k : Fin r × Fin v | k.1 = j}) (T := {k : Fin r × Fin v | k.1 ∈ S})
      (by
        rw [Set.disjoint_left]
        intro k hk1 hk2
        exact hj (by simpa [hk1.symm] using hk2))
    have hgrp : ∀ i, MeasurableSet[⨆ k ∈ {k : Fin r × Fin v | k.1 = i},
        MeasurableSpace.comap (ξ k) inferInstance] (A i) := by
      intro i
      have hle : (⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance) ≤
          ⨆ k ∈ {k : Fin r × Fin v | k.1 = i}, MeasurableSpace.comap (ξ k) inferInstance :=
        iSup_le fun b => le_iSup₂_of_le (i, b) rfl le_rfl
      exact hle _ (hA i)
    have hgrpS : MeasurableSet[⨆ k ∈ {k : Fin r × Fin v | k.1 ∈ S},
        MeasurableSpace.comap (ξ k) inferInstance] (⋂ i ∈ S, A i) := by
      refine Finset.measurableSet_biInter S (fun i hi => ?_)
      have hle : (⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance) ≤
          ⨆ k ∈ {k : Fin r × Fin v | k.1 ∈ S}, MeasurableSpace.comap (ξ k) inferInstance :=
        iSup_le fun b => le_iSup₂_of_le (i, b) hi le_rfl
      exact hle _ (hA i)
    rw [Finset.set_biInter_insert, Finset.prod_insert hj, ← ih]
    exact (Indep_iff _ _ _).mp hI _ _ (hgrp j) hgrpS

lemma cheb_sum {v : ℕ} (U : Fin v → Ω → ℝ) (hL : ∀ b, MemLp (U b) 2 μ)
    (h0 : ∀ b, ∫ ω, U b ω ∂μ = 0) (hind : ∀ b c, b ≠ c → IndepFun (U b) (U c) μ)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |∑ b, U b ω|} ≤ (∑ b, ∫ ω, U b ω ^ 2 ∂μ) / c ^ 2 := by
  have hX : MemLp (∑ b, U b) 2 μ := memLp_finsetSum' _ (fun b _ => hL b)
  have hmean : μ[∑ b, U b] = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun b _ => (hL b).integrable (by norm_num))]
    simp [h0]
  have hvar : variance (∑ b, U b) μ = ∑ b, ∫ ω, U b ω ^ 2 ∂μ := by
    rw [IndepFun.variance_sum (fun b _ => hL b) (fun b _ c _ hbc => hind b c hbc)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [variance_of_integral_eq_zero (hL b).aemeasurable (h0 b)]
  have := meas_ge_le_variance_div_sq hX hc
  rw [hmean, hvar] at this
  have hset : {ω | c ≤ |(∑ b, U b) ω - 0|} = {ω | c ≤ |∑ b, U b ω|} := by
    ext ω; simp
  rw [hset] at this
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rw [ENNReal.toReal_ofReal] at h2
  · exact h2
  · apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun b _ => integral_nonneg fun ω => sq_nonneg _

omit [IsProbabilityMeasure μ] in
lemma grp_meas {r v : ℕ} (ξ : Fin r × Fin v → Ω → ℂ) (i : Fin r) (T : Set (Fin v → ℂ))
    (hT : MeasurableSet T) :
    MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance]
      {ω | (fun b => ξ (i, b) ω) ∈ T} := by
  have hg : Measurable[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance]
      (fun ω b => ξ (i, b) ω) := by
    refine @measurable_pi_lambda Ω (Fin v) (fun _ => ℂ)
      (⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance) _ _ (fun b => ?_)
    exact (comap_measurable (ξ (i, b))).mono
      (le_iSup (fun b => MeasurableSpace.comap (ξ (i, b)) inferInstance) b) le_rfl
  exact hg hT

lemma prod_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ) (p : ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ p) : ∏ i ∈ S, f i ≤ p ^ S.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => h1 i)

open Classical in
lemma part1 {r : ℕ} (hr : Odd r) (p : ℝ) (hp0 : 0 ≤ p) (E : Fin r → Set Ω)
    (hind : iIndepSet E μ) (hE : ∀ i, (μ (E i)).toReal ≤ p) :
    (μ {ω | (r + 1) / 2 ≤ (Finset.univ.filter fun i => ω ∈ E i).card}).toReal ≤
      (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) := by
  classical
  have := union_bound (μ := μ) ((r + 1) / 2)
    {ω | (r + 1) / 2 ≤ (Finset.univ.filter fun i => ω ∈ E i).card}
    (fun S => ⋂ i ∈ S, E i) ?_ (p ^ ((r + 1) / 2)) ?_
  · exact this
  · intro ω hω
    obtain ⟨T, hT, hT2⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun i => ω ∈ E i)
      (n := (r + 1) / 2) hω
    simp only [Set.mem_iUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT2⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact (Finset.mem_filter.mp (hT hi)).2
  · intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    rw [measureReal_def, hind.meas_biInter S, ENNReal.toReal_prod, ← hc]
    exact prod_bound S _ p (fun i => ENNReal.toReal_nonneg) hE

end general

section two

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma re_mean {v : ℕ} (hv : 1 ≤ v) (x : ℂ) (y : Fin v → ℂ) :
    ((1 / (v : ℂ)) * ∑ b, y b - x).re = (1 / (v : ℝ)) * ∑ b, (y b - x).re ∧
    ((1 / (v : ℂ)) * ∑ b, y b - x).im = (1 / (v : ℝ)) * ∑ b, (y b - x).im := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  have h : (1 / (v : ℂ)) * ∑ b, y b - x = ((1 / (v : ℝ) : ℝ) : ℂ) * ∑ b, (y b - x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
    simp
  rw [h]
  constructor
  · rw [Complex.re_ofReal_mul, Complex.re_sum]
  · rw [Complex.im_ofReal_mul, Complex.im_sum]

lemma part2 {r : ℕ} (hr : Odd r) (x : ℂ) (ν w : ℝ) (hν : 0 ≤ ν) (hw : 0 < w) (v : ℕ)
    (hv : 1 ≤ v) (ξ : Fin r × Fin v → Ω → ℂ) (hm : ∀ ib, Measurable (ξ ib))
    (hind : iIndepFun ξ μ) (hint : ∀ ib, Integrable (ξ ib) μ)
    (hmean : ∀ ib, ∫ ω, ξ ib ω ∂μ = x)
    (hint2 : ∀ ib, Integrable (fun ω => ‖ξ ib ω - x‖ ^ 2) μ)
    (hvar : ∀ ib, ∫ ω, ‖ξ ib ω - x‖ ^ 2 ∂μ ≤ ν) :
    (μ {ω | Real.sqrt 2 * w ≤
      ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖}).toReal ≤
      (r.choose ((r + 1) / 2) : ℝ) * (min 1 (ν / (v * w ^ 2))) ^ ((r + 1) / 2) := by
  classical
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  set P : ℝ := ν / (v * w ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  set m := (r + 1) / 2 with hmdef
  have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hr; omega
  -- real and imaginary parts
  let U : Fin r × Fin v → Ω → ℝ := fun ib ω => (ξ ib ω - x).re
  let W : Fin r × Fin v → Ω → ℝ := fun ib ω => (ξ ib ω - x).im
  have hUm : ∀ ib, Measurable (U ib) := fun ib => by
    exact Complex.continuous_re.measurable.comp ((hm ib).sub_const x)
  have hWm : ∀ ib, Measurable (W ib) := fun ib => by
    exact Complex.continuous_im.measurable.comp ((hm ib).sub_const x)
  have hsq : ∀ ib ω, U ib ω ^ 2 + W ib ω ^ 2 = ‖ξ ib ω - x‖ ^ 2 := by
    intro ib ω
    simp only [U, W]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hUi : ∀ ib, Integrable (fun ω => U ib ω ^ 2) μ := fun ib =>
    (hint2 ib).mono' ((hUm ib).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have := hsq ib ω
        have h2 : 0 ≤ W ib ω ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith)
  have hWi : ∀ ib, Integrable (fun ω => W ib ω ^ 2) μ := fun ib =>
    (hint2 ib).mono' ((hWm ib).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have := hsq ib ω
        have h2 : 0 ≤ U ib ω ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith)
  have hUL : ∀ ib, MemLp (U ib) 2 μ := fun ib =>
    (memLp_two_iff_integrable_sq (hUm ib).aestronglyMeasurable).mpr (hUi ib)
  have hWL : ∀ ib, MemLp (W ib) 2 μ := fun ib =>
    (memLp_two_iff_integrable_sq (hWm ib).aestronglyMeasurable).mpr (hWi ib)
  have hdiff : ∀ ib, ∫ ω, (ξ ib ω - x) ∂μ = 0 := fun ib => by
    rw [integral_sub (hint ib) (integrable_const x), hmean ib]; simp
  have hU0 : ∀ ib, ∫ ω, U ib ω ∂μ = 0 := fun ib => by
    have hi : Integrable (fun ω => ξ ib ω - x) μ := (hint ib).sub (integrable_const x)
    have := integral_re hi
    rw [hdiff ib] at this
    simpa [U] using this
  have hW0 : ∀ ib, ∫ ω, W ib ω ∂μ = 0 := fun ib => by
    have hi : Integrable (fun ω => ξ ib ω - x) μ := (hint ib).sub (integrable_const x)
    have := integral_im hi
    rw [hdiff ib] at this
    simpa [W] using this
  have hUW : ∀ ib, ∫ ω, U ib ω ^ 2 ∂μ + ∫ ω, W ib ω ^ 2 ∂μ ≤ ν := fun ib => by
    rw [← integral_add (hUi ib) (hWi ib)]
    have : (fun ω => U ib ω ^ 2 + W ib ω ^ 2) = fun ω => ‖ξ ib ω - x‖ ^ 2 := funext (hsq ib)
    rw [this]; exact hvar ib
  have hU_ind : ∀ i b c, b ≠ c → IndepFun (U (i, b)) (U (i, c)) μ := by
    intro i b c hbc
    have h1 := hind.indepFun (i := (i, b)) (j := (i, c)) (by simpa using hbc)
    exact h1.comp (Complex.continuous_re.measurable.comp (measurable_id.sub_const x))
      (Complex.continuous_re.measurable.comp (measurable_id.sub_const x))
  have hW_ind : ∀ i b c, b ≠ c → IndepFun (W (i, b)) (W (i, c)) μ := by
    intro i b c hbc
    have h1 := hind.indepFun (i := (i, b)) (j := (i, c)) (by simpa using hbc)
    exact h1.comp (Complex.continuous_im.measurable.comp (measurable_id.sub_const x))
      (Complex.continuous_im.measurable.comp (measurable_id.sub_const x))
  -- the events
  let A : Fin r → Set Ω := fun i => {ω | (v : ℝ) * w ≤ |∑ b, U (i, b) ω|}
  let B : Fin r → Set Ω := fun i => {ω | (v : ℝ) * w ≤ |∑ b, W (i, b) ω|}
  let s : Fin r → ℝ := fun i => (∑ b, ∫ ω, U (i, b) ω ^ 2 ∂μ) / ((v : ℝ) * w) ^ 2
  let t : Fin r → ℝ := fun i => (∑ b, ∫ ω, W (i, b) ω ^ 2 ∂μ) / ((v : ℝ) * w) ^ 2
  have hvw : 0 < (v : ℝ) * w := by positivity
  have hAs : ∀ i, μ.real (A i) ≤ s i := fun i =>
    cheb_sum (fun b => U (i, b)) (fun b => hUL _) (fun b => hU0 _) (hU_ind i) hvw
  have hBt : ∀ i, μ.real (B i) ≤ t i := fun i =>
    cheb_sum (fun b => W (i, b)) (fun b => hWL _) (fun b => hW0 _) (hW_ind i) hvw
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun b _ => integral_nonneg fun ω => sq_nonneg _
  have ht0 : ∀ i, 0 ≤ t i := fun i => by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun b _ => integral_nonneg fun ω => sq_nonneg _
  have hst : ∀ i, s i + t i ≤ P := fun i => by
    have h1 : s i + t i = (∑ b, (∫ ω, U (i, b) ω ^ 2 ∂μ + ∫ ω, W (i, b) ω ^ 2 ∂μ)) /
        ((v : ℝ) * w) ^ 2 := by
      simp only [s, t, Finset.sum_add_distrib]; ring
    rw [h1]
    have h2 : ∑ b, (∫ ω, U (i, b) ω ^ 2 ∂μ + ∫ ω, W (i, b) ω ^ 2 ∂μ) ≤ v * ν := by
      calc _ ≤ ∑ _b : Fin v, ν := Finset.sum_le_sum fun b _ => hUW _
        _ = v * ν := by simp
    rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (v * ν) * (v * w ^ 2) := by gcongr
      _ = ν * ((v : ℝ) * w) ^ 2 := by ring
  -- independence of the events across groups
  have hAm : ∀ i, MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance] (A i) := by
    intro i
    have hT : MeasurableSet {y : Fin v → ℂ | (v : ℝ) * w ≤ |∑ b, (y b - x).re|} := by
      refine measurableSet_le measurable_const ?_
      fun_prop
    exact grp_meas ξ i _ hT
  have hBm : ∀ i, MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance] (B i) := by
    intro i
    have hT : MeasurableSet {y : Fin v → ℂ | (v : ℝ) * w ≤ |∑ b, (y b - x).im|} := by
      refine measurableSet_le measurable_const ?_
      fun_prop
    exact grp_meas ξ i _ hT
  -- the inclusion
  have hsub : {ω | Real.sqrt 2 * w ≤
      ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖} ⊆
      ⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)),
        ((⋂ i ∈ S, A i) ∪ (⋂ i ∈ S, B i)) := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    set lam := NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) with hlam
    have hnorm : ‖lam - x‖ ^ 2 = (lam - x).re ^ 2 + (lam - x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hbig : w ≤ |(lam - x).re| ∨ w ≤ |(lam - x).im| := by
      by_contra hcon
      push_neg at hcon
      have h1 : (lam - x).re ^ 2 < w ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hcon.1 (abs_nonneg _) (by norm_num)
      have h2 : (lam - x).im ^ 2 < w ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hcon.2 (abs_nonneg _) (by norm_num)
      have h3 : (Real.sqrt 2 * w) ^ 2 ≤ ‖lam - x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hω 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm] at h3
      linarith
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_iInter]
    rcases hbig with h | h
    · obtain ⟨S, hS, hS2⟩ := median_dev hr (fun i => ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).re) x.re w
        (by simpa [hlam, NonadaptiveSFT.cmedian] using h)
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Or.inl ?_⟩
      intro i hi
      have h1 := hS2 i hi
      have h2 := (re_mean hv x (fun b => ξ (i, b) ω)).1
      show (v : ℝ) * w ≤ |∑ b, (ξ (i, b) ω - x).re|
      have h3 : ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).re - x.re =
          (1 / (v : ℝ)) * ∑ b, (ξ (i, b) ω - x).re := by
        rw [← h2]; simp
      rw [h3, abs_mul, abs_of_pos (by positivity)] at h1
      have : (v : ℝ) * w ≤ (v : ℝ) * ((1 / (v : ℝ)) * |∑ b, (ξ (i, b) ω - x).re|) := by
        gcongr
      rwa [← mul_assoc, mul_one_div_cancel hvpos.ne', one_mul] at this
    · obtain ⟨S, hS, hS2⟩ := median_dev hr (fun i => ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).im) x.im w
        (by simpa [hlam, NonadaptiveSFT.cmedian] using h)
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Or.inr ?_⟩
      intro i hi
      have h1 := hS2 i hi
      have h2 := (re_mean hv x (fun b => ξ (i, b) ω)).2
      show (v : ℝ) * w ≤ |∑ b, (ξ (i, b) ω - x).im|
      have h3 : ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).im - x.im =
          (1 / (v : ℝ)) * ∑ b, (ξ (i, b) ω - x).im := by
        rw [← h2]; simp
      rw [h3, abs_mul, abs_of_pos (by positivity)] at h1
      have : (v : ℝ) * w ≤ (v : ℝ) * ((1 / (v : ℝ)) * |∑ b, (ξ (i, b) ω - x).im|) := by
        gcongr
      rwa [← mul_assoc, mul_one_div_cancel hvpos.ne', one_mul] at this
  -- the union bound
  have hmain : (μ {ω | Real.sqrt 2 * w ≤
      ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖}).toReal ≤
      (r.choose m : ℝ) * P ^ m := by
    refine union_bound (μ := μ) m _ (fun S => (⋂ i ∈ S, A i) ∪ (⋂ i ∈ S, B i)) hsub _ ?_
    intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def, measureReal_def, group_inter ξ hm hind A hAm S,
      group_inter ξ hm hind B hBm S, ENNReal.toReal_prod, ENNReal.toReal_prod]
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨i0, hi0⟩ := hne
    have := Finset.prod_add_prod_le (s := S) (i := i0)
      (f := fun _ => P) (g := fun i => (μ (A i)).toReal) (h := fun i => (μ (B i)).toReal) hi0
      (by
        have h1 := hAs i0
        have h2 := hBt i0
        have := hst i0
        simp only [measureReal_def] at h1 h2
        linarith)
      (fun j _ _ => by
        have h1 := hAs j
        have := hst j
        have := ht0 j
        simp only [measureReal_def] at h1
        linarith)
      (fun j _ _ => by
        have h1 := hBt j
        have := hst j
        have := hs0 j
        simp only [measureReal_def] at h1
        linarith)
      (fun j _ => ENNReal.toReal_nonneg) (fun j _ => ENNReal.toReal_nonneg)
    simpa [hc] using this
  rcases le_total P 1 with hP1 | hP1
  · rw [min_eq_right hP1]; exact hmain
  · rw [min_eq_left hP1, one_pow, mul_one]
    have h1 : (μ {ω | Real.sqrt 2 * w ≤
        ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖}).toReal ≤ 1 := by
      have := measureReal_le_one (μ := μ) (s := {ω | Real.sqrt 2 * w ≤
        ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖})
      simpa [measureReal_def] using this
    have h2 : (1 : ℝ) ≤ (r.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by obtain ⟨k, rfl⟩ := hr; omega)
    linarith

end two



end NonadaptiveSFT.Dev.Lemma5


namespace NonadaptiveSFT

open Classical in
theorem chk_lemma_5 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ) (hr : Odd r) :
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (E : Fin r → Set Ω), (∀ i, MeasurableSet (E i)) →
      iIndepSet E μ → (∀ i, (μ (E i)).toReal ≤ p) →
      let count : Ω → ℕ := fun ω => (Finset.univ.filter fun i => ω ∈ E i).card
      (μ {ω | (r + 1) / 2 ≤ count ω}).toReal ≤ (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ∧
      (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ≤ 1 / 4 * (4 * p) ^ ((r + 1) / 2)) ∧
    (∀ (x : ℂ) (ν w : ℝ), 0 ≤ ν → 0 < w → ∀ (v : ℕ), 1 ≤ v →
      ∀ ξ : Fin r × Fin v → Ω → ℂ, (∀ ib, Measurable (ξ ib)) → iIndepFun ξ μ →
      (∀ ib, Integrable (ξ ib) μ) → (∀ ib, ∫ ω, ξ ib ω ∂μ = x) →
      (∀ ib, Integrable (fun ω => ‖ξ ib ω - x‖ ^ 2) μ) →
      (∀ ib, ∫ ω, ‖ξ ib ω - x‖ ^ 2 ∂μ ≤ ν) →
      let mean : Fin r → Ω → ℂ := fun i ω => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω
      let lam : Ω → ℂ := fun ω => cmedian fun i => mean i ω
      let p : ℝ := min 1 (ν / (v * w ^ 2))
      (μ {ω | Real.sqrt 2 * w ≤ ‖lam ω - x‖}).toReal ≤
          (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ∧
        (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ≤ 1 / 4 * (4 * p) ^ ((r + 1) / 2)) := by
  refine ⟨?_, ?_⟩
  · intro p hp0 hp1 E hE hind hpE count
    exact ⟨Dev.Lemma5.part1 hr p hp0 E hind hpE, Dev.Lemma5.final_ineq hr p hp0⟩
  · intro x ν w hν hw v hv ξ hm hind hint hmean hint2 hvar mean lam p
    have hp0 : 0 ≤ p := by
      have : 0 ≤ ν / (v * w ^ 2) := by positivity
      exact le_min zero_le_one this
    exact ⟨Dev.Lemma5.part2 hr x ν w hν hw v hv ξ hm hind hint hmean hint2 hvar,
      Dev.Lemma5.final_ineq hr p hp0⟩

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_lemma_5 := @NonadaptiveSFT.chk_lemma_5
