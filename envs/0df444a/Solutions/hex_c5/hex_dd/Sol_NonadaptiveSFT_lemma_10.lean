-- Prove2me | solution 1 for NonadaptiveSFT.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:49:37.34809+00:00
-- url     : https://prove2.me/submissions/0584b3b3-5608-4664-8a6f-ce0176140a20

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

section
open MeasureTheory ProbabilityTheory

namespace NonadaptiveSFT.Dev.Lemma10


section bridge
variable {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

noncomputable def muZ (pZ : Z → ℝ) : Measure Z :=
  ∑ z, ENNReal.ofReal (pZ z) • Measure.dirac z

lemma muZ_singleton (pZ : Z → ℝ) (z : Z) : muZ pZ {z} = ENNReal.ofReal (pZ z) := by
  classical
  unfold muZ
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp [Measure.dirac_apply', Set.indicator]

instance muZ_fin (pZ : Z → ℝ) : IsFiniteMeasure (muZ pZ) := by
  classical
  refine ⟨?_⟩
  unfold muZ
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 (fun z _ => ?_)
  simp [ENNReal.mul_lt_top]

lemma muZ_univ (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z) (h1 : ∑ z, pZ z = 1) :
    muZ pZ Set.univ = 1 := by
  classical
  have : (Set.univ : Set Z) = ↑(Finset.univ : Finset Z) := by simp
  rw [this, ← sum_measure_singleton]
  simp only [muZ_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => h0 z), h1]; simp

lemma pi_toReal {ι : Type} [Fintype ι] [DecidableEq ι] (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z)
    (P : (ι → Z) → Prop) [DecidablePred P] :
    ((Measure.pi (fun _ : ι => muZ pZ)) {zs | P zs}).toReal
      = ∑ zs : ι → Z, (∏ i, pZ (zs i)) * (if P zs then 1 else 0) := by
  classical
  have h1 : (Measure.pi (fun _ : ι => muZ pZ)) {zs | P zs}
      = ∑ x ∈ Finset.univ.filter P, (Measure.pi (fun _ : ι => muZ pZ)) {x} := by
    rw [sum_measure_singleton]; congr 1; ext; simp
  rw [h1, ENNReal.toReal_sum (fun x _ => by
    rw [Measure.pi_singleton]; exact ENNReal.prod_ne_top (fun i _ => by rw [muZ_singleton]; exact ENNReal.ofReal_ne_top))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun zs _ => ?_)
  rw [Measure.pi_singleton]
  simp only [muZ_singleton]
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (h0 _)]
  split_ifs <;> simp


lemma int_muZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z)
    (f : Z → E) : ∫ z, f z ∂(muZ pZ) = ∑ z, pZ z • f z := by
  classical
  unfold muZ
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 z)]
  · intro z _
    haveI : IsFiniteMeasure (ENNReal.ofReal (pZ z) • Measure.dirac z) := ⟨by simp⟩
    exact (Integrable.of_finite)

end bridge


section anchor
variable {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

lemma anchor_err {β : Type} [Fintype β] [DecidableEq β] (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z)
    (h1 : ∑ z, pZ z = 1) (v : ℕ) (hv : 1 ≤ v) (ι : Fin 3 × Fin v → β) (hι : Function.Injective ι)
    (V₀ : Z → ℂ) (ν w : ℝ) (hν : 0 ≤ ν) (hw : 0 < w)
    (hvar : ∑ z, pZ z * ‖V₀ z - ∑ z', (pZ z' : ℂ) * V₀ z'‖ ^ 2 ≤ ν) :
    ∑ zs : β → Z, (∏ i, pZ (zs i)) *
      (if Real.sqrt 2 * w ≤ ‖cmedian (fun l : Fin 3 =>
          (1 / (v : ℂ)) * ∑ b : Fin v, V₀ (zs (ι (l, b)))) - ∑ z', (pZ z' : ℂ) * V₀ z'‖ then 1 else 0)
    ≤ 3 * (min 1 (ν / (v * w ^ 2))) ^ 2 := by
  classical
  haveI : IsProbabilityMeasure (muZ pZ) := ⟨muZ_univ pZ h0 h1⟩
  set μ : Measure (β → Z) := Measure.pi (fun _ : β => muZ pZ) with hμ
  haveI : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set x : ℂ := ∑ z', (pZ z' : ℂ) * V₀ z' with hx
  have key := (NonadaptiveSFT.chk_lemma_5 μ 3 (by decide)).2 x ν w hν hw v hv
    (fun ib zs => V₀ (zs (ι ib))) (fun ib => measurable_of_finite _) ?_ (fun ib => Integrable.of_finite)
    ?_ (fun ib => Integrable.of_finite) ?_
  · have hb := key.1
    simp only at hb
    rw [pi_toReal pZ h0 _] at hb
    have : (Nat.choose 3 ((3 + 1) / 2) : ℝ) = 3 := by norm_num [Nat.choose]
    rw [this] at hb
    exact hb
  · exact (iIndepFun_pi (μ := fun _ : β => muZ pZ) (X := fun _ => V₀)
      (fun _ => (measurable_of_finite _).aemeasurable)).precomp hι
  · intro ib
    have := (measurePreserving_eval (fun _ : β => muZ pZ) (ι ib)).map_eq
    have h2 : ∫ ω, V₀ (ω (ι ib)) ∂μ = ∫ z, V₀ z ∂(muZ pZ) := by
      rw [← this, integral_map (measurable_pi_apply _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    rw [h2, int_muZ pZ h0]
    simp [hx, Complex.real_smul]
  · intro ib
    have := (measurePreserving_eval (fun _ : β => muZ pZ) (ι ib)).map_eq
    have h2 : ∫ ω, ‖V₀ (ω (ι ib)) - x‖ ^ 2 ∂μ = ∫ z, ‖V₀ z - x‖ ^ 2 ∂(muZ pZ) := by
      rw [← this, integral_map (measurable_pi_apply _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    rw [h2, int_muZ pZ h0]
    simpa using hvar

end anchor



/-- product weights: general factorization. -/
lemma sum_pi_prod {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (g : ι → X → ℝ) :
    ∑ u : ι → X, ∏ i, g i (u i) = ∏ i, ∑ x, g i x := by
  rw [Fintype.prod_sum]

/-- marginalisation of one coordinate -/
lemma marg_one {ι U : Type} [Fintype ι] [DecidableEq ι] [Fintype U] (pU : U → ℝ)
    (h1 : ∑ u, pU u = 1) (a : ι) (f : U → ℝ) :
    ∑ u : ι → U, (∏ i, pU (u i)) * f (u a) = ∑ x, pU x * f x := by
  have := sum_pi_prod (fun (i : ι) (x : U) => pU x * (if i = a then f x else 1))
  have h2 : ∀ u : ι → U, ∏ i, (pU (u i) * (if i = a then f (u i) else 1)) = (∏ i, pU (u i)) * f (u a) := by
    intro u
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']; simp
  simp only [h2] at this
  rw [this, Finset.prod_eq_single a]
  · simp
  · intro i _ hi; simp [hi, h1]
  · simp

/-- independence of groups -/
lemma indep_groups {G α β U Z : Type} [Fintype G] [DecidableEq G] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype U] [Fintype Z] (pU : U → ℝ) (pZ : Z → ℝ)
    (hU : ∑ u, pU u = 1) (hZ : ∑ z, pZ z = 1)
    (E : G → (α → U) → (β → Z) → Prop) [∀ g u z, Decidable (E g u z)] (S : Finset G) :
    ∑ u : G → α → U, ∑ z : G → β → Z,
      (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) * (∏ g ∈ S, if E g (u g) (z g) then (1:ℝ) else 0)
    = ∏ g ∈ S, ∑ u : α → U, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) *
        (if E g u z then (1:ℝ) else 0) := by
  classical
  have hW : ∑ u : α → U, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) = 1 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_pi_prod (fun (_ : α) (x : U) => pU x),
      sum_pi_prod (fun (_ : β) (x : Z) => pZ x)]
    simp [hU, hZ]
  let φ : G → (α → U) × (β → Z) → ℝ := fun g ω =>
    (∏ a, pU (ω.1 a)) * (∏ b, pZ (ω.2 b)) * (if g ∈ S then (if E g ω.1 ω.2 then (1:ℝ) else 0) else 1)
  have hφ : ∀ g, ∑ ω : (α → U) × (β → Z), φ g ω
      = if g ∈ S then ∑ u : α → U, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) *
        (if E g u z then (1:ℝ) else 0) else 1 := by
    intro g
    by_cases hg : g ∈ S
    · simp only [φ, hg, if_true]
      rw [Fintype.sum_prod_type]
    · simp only [φ, hg, if_false, mul_one]
      rw [Fintype.sum_prod_type]; exact hW
  have step := sum_pi_prod (fun (g : G) (ω : (α → U) × (β → Z)) => φ g ω)
  simp_rw [hφ] at step
  rw [Finset.prod_ite_mem] at step
  simp only [Finset.univ_inter] at step
  rw [← step]
  let e : (G → (α → U) × (β → Z)) ≃ ((G → α → U) × (G → β → Z)) := Equiv.arrowProdEquivProdArrow _ _ _
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp only [e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, φ]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem]
  simp




lemma dyadic_pt (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    t * min 1 (3 * (x / t) ^ 2) ≤ 18 * x * (x / (x + t) - x / (x + 2 * t)) := by
  have hd : x / (x + t) - x / (x + 2 * t) = x * t / ((x + t) * (x + 2 * t)) := by
    field_simp; ring
  rw [hd]
  have hpos : 0 < (x + t) * (x + 2 * t) := by positivity
  rcases le_total x t with h | h
  · calc t * min 1 (3 * (x / t) ^ 2) ≤ t * (3 * (x / t) ^ 2) := by
          gcongr; exact min_le_right _ _
      _ ≤ _ := by
          rw [← mul_div_assoc, le_div_iff₀ hpos]
          have : t * (3 * (x / t) ^ 2) = 3 * x ^ 2 / t := by field_simp
          rw [this, div_mul_eq_mul_div, div_le_iff₀ ht]
          nlinarith [mul_pos hx ht, mul_pos hx hx, mul_pos ht ht, mul_nonneg hx.le (sub_nonneg.2 h), mul_nonneg ht.le (sub_nonneg.2 h)]
  · calc t * min 1 (3 * (x / t) ^ 2) ≤ t * 1 := by gcongr; exact min_le_left _ _
      _ ≤ _ := by
          rw [mul_one, ← mul_div_assoc, le_div_iff₀ hpos]
          nlinarith [mul_pos hx ht, mul_pos hx hx, mul_pos ht ht, mul_nonneg ht.le (sub_nonneg.2 h), mul_nonneg hx.le (sub_nonneg.2 h)]

lemma dyadic_sum (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range N, (2:ℝ) ^ j * min 1 (3 * (x / 2 ^ j) ^ 2) ≤ 18 * x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have : ∀ j ∈ Finset.range N, (2:ℝ) ^ j * min 1 (3 * (x / 2 ^ j) ^ 2) ≤
      18 * x * (x / (x + 2 ^ j) - x / (x + 2 ^ (j + 1))) := by
    intro j _
    have := dyadic_pt ((2:ℝ) ^ j) x (by positivity) hx
    have e : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e]; exact this
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.mul_sum]
  have := Finset.sum_range_sub' (fun j => x / (x + (2:ℝ) ^ j)) N
  rw [this]
  have h0 : x / (x + 2 ^ 0) ≤ 1 := by rw [pow_zero, div_le_one (by positivity)]; linarith
  have h1 : 0 ≤ x / (x + (2:ℝ) ^ N) := by positivity
  nlinarith




lemma phi_pt (e : ℕ) (y : ℝ) (hy : 1 / 8 ≤ y) :
    min y ((2:ℝ) ^ e) ≤ ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * (if (2:ℝ) ^ j / 8 ≤ y then 1 else 0) := by
  induction e with
  | zero => 
    simp
    rcases le_total y 1 with h | h
    · rw [if_pos (by linarith)]; simpa using h
    · rw [if_pos (by linarith)]; simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (2:ℝ) ^ (e + 1) / 8 ≤ y
    · rw [if_pos h, mul_one]
      have : 0 ≤ ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * (if (2:ℝ) ^ j / 8 ≤ y then 1 else 0) :=
        Finset.sum_nonneg (fun j _ => by positivity)
      calc _ ≤ (2:ℝ) ^ (e + 1) := min_le_right _ _
        _ ≤ _ := by linarith
    · rw [if_neg h, mul_zero, add_zero]
      push_neg at h
      have h2 : y < (2:ℝ) ^ e := by
        have : (2:ℝ) ^ (e + 1) = 2 * 2 ^ e := by ring
        have hp : (0:ℝ) < 2 ^ e := by positivity
        linarith
      have : min y ((2:ℝ) ^ (e + 1)) = min y ((2:ℝ) ^ e) := by
        rw [min_eq_left h2.le, min_eq_left]
        have : (2:ℝ) ^ (e + 1) = 2 * 2 ^ e := by ring
        have hp : (0:ℝ) < 2 ^ e := by positivity
        linarith
      rw [this]; exact ih

lemma phi_exp {U : Type} [Fintype U] (e : ℕ) (pU : U → ℝ) (h0 : ∀ u, 0 ≤ pU u) (h1 : ∑ u, pU u = 1)
    (Y : U → ℝ) (hY0 : ∀ u, 0 ≤ Y u) (hY1 : 1 ≤ ∑ u, pU u * Y u)
    (hY2 : ∑ u, pU u * Y u ^ 2 ≤ 2 ^ e) :
    5 / 8 ≤ ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * ∑ u, pU u * (if (2:ℝ) ^ j / 8 ≤ Y u then 1 else 0) := by
  have hK : (0:ℝ) < 2 ^ e := by positivity
  have pt : ∀ u, Y u - Y u ^ 2 / (4 * 2 ^ e) - 1 / 8 ≤
      ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * (if (2:ℝ) ^ j / 8 ≤ Y u then 1 else 0) := by
    intro u
    have hnn : 0 ≤ ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * (if (2:ℝ) ^ j / 8 ≤ Y u then 1 else 0) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    have hm : Y u - Y u ^ 2 / (4 * 2 ^ e) ≤ min (Y u) (2 ^ e) := by
      rcases le_total (Y u) (2 ^ e) with h | h
      · rw [min_eq_left h]; have : 0 ≤ Y u ^ 2 / (4 * 2 ^ e) := by positivity
        linarith
      · rw [min_eq_right h]
        have : Y u - 2 ^ e ≤ Y u ^ 2 / (4 * 2 ^ e) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (Y u - 2 * 2 ^ e)]
        linarith
    by_cases hy : 1 / 8 ≤ Y u
    · have := phi_pt e (Y u) hy
      linarith
    · push_neg at hy
      have : 0 ≤ Y u ^ 2 / (4 * 2 ^ e) := by positivity
      linarith [hY0 u]
  have hsum : ∑ u, pU u * (Y u - Y u ^ 2 / (4 * 2 ^ e) - 1 / 8) ≤
      ∑ u, pU u * ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * (if (2:ℝ) ^ j / 8 ≤ Y u then 1 else 0) :=
    Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (pt u) (h0 u))
  have hlhs : ∑ u, pU u * (Y u - Y u ^ 2 / (4 * 2 ^ e) - 1 / 8)
      = (∑ u, pU u * Y u) - (∑ u, pU u * Y u ^ 2) / (4 * 2 ^ e) - 1 / 8 := by
    have : ∀ u, pU u * (Y u - Y u ^ 2 / (4 * 2 ^ e) - 1 / 8)
        = pU u * Y u - (pU u * Y u ^ 2) / (4 * 2 ^ e) - pU u / 8 := by intro u; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_div, h1]
  have hswap : ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * ∑ u, pU u * (if (2:ℝ) ^ j / 8 ≤ Y u then 1 else 0)
      = ∑ u, pU u * ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * (if (2:ℝ) ^ j / 8 ≤ Y u then 1 else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hswap]
  refine le_trans ?_ hsum
  rw [hlhs]
  have : (∑ u, pU u * Y u ^ 2) / (4 * 2 ^ e) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith




lemma var_le {Z : Type} [Fintype Z] (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z) (h1 : ∑ z, pZ z = 1)
    (V₀ : Z → ℂ) :
    ∑ z, pZ z * ‖V₀ z - ∑ z', (pZ z' : ℂ) * V₀ z'‖ ^ 2 ≤ ∑ z, pZ z * ‖V₀ z‖ ^ 2 := by
  set h : ℂ := ∑ z', (pZ z' : ℂ) * V₀ z' with hh
  have hin : ∑ z, pZ z * inner ℝ (V₀ z) h = ‖h‖ ^ 2 := by
    have : ∑ z, pZ z * inner ℝ (V₀ z) h = inner ℝ (∑ z, pZ z • V₀ z) h := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [real_inner_smul_left]
    rw [this]
    have h2 : ∑ z, pZ z • V₀ z = h := by
      rw [hh]; simp [Complex.real_smul]
    rw [h2, real_inner_self_eq_norm_sq]
  have : ∀ z, pZ z * ‖V₀ z - h‖ ^ 2 =
      pZ z * ‖V₀ z‖ ^ 2 - 2 * (pZ z * inner ℝ (V₀ z) h) + pZ z * ‖h‖ ^ 2 := by
    intro z; rw [norm_sub_sq_real]; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hin, ← Finset.sum_mul, h1]
  nlinarith [sq_nonneg ‖h‖]



section rep
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- block length at scale `j` -/
def vN (e j : ℕ) : ℕ := 2 ^ 32 * 2 ^ (e - j)

lemma vN_pos (e j : ℕ) : 1 ≤ vN e j := by
  unfold vN; exact Nat.one_le_iff_ne_zero.2 (by positivity)

noncomputable def lamA (e : ℕ) (sc : α → ℕ) (ι : ∀ a, Fin 3 × Fin (vN e (sc a)) → β)
    (vals : β → ℂ) (a : α) : ℂ :=
  cmedian (fun l : Fin 3 => (1 / (vN e (sc a) : ℂ)) * ∑ b : Fin (vN e (sc a)), vals (ι a (l, b)))

noncomputable def PrR (pU : U → ℝ) (pZ : Z → ℝ) (E : (α → U) → (β → Z) → Prop) : ℝ :=
  open Classical in
  ∑ u : α → U, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) * (if E u z then 1 else 0)

def valsOf (V : U → Z → ℂ) (π₁ : β → α) (u : α → U) (z : β → Z) : β → ℂ :=
  fun b => V (u (π₁ b)) (z b)

lemma PrR_mono (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u) (h0Z : ∀ z, 0 ≤ pZ z)
    (E E' : (α → U) → (β → Z) → Prop) (h : ∀ u z, E u z → E' u z) :
    PrR pU pZ E ≤ PrR pU pZ E' := by
  classical
  unfold PrR
  refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun z _ => ?_))
  have : 0 ≤ (∏ a, pU (u a)) * (∏ b, pZ (z b)) :=
    mul_nonneg (Finset.prod_nonneg (fun a _ => h0U _)) (Finset.prod_nonneg (fun a _ => h0Z _))
  refine mul_le_mul_of_nonneg_left ?_ this
  by_cases hE : E u z
  · simp [hE, h u z hE]
  · simp only [hE, if_false]; split_ifs <;> simp

lemma PrR_union {ι : Type} [Fintype ι] (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h0Z : ∀ z, 0 ≤ pZ z) (E : ι → (α → U) → (β → Z) → Prop) :
    PrR pU pZ (fun u z => ∃ i, E i u z) ≤ ∑ i, PrR pU pZ (E i) := by
  classical
  unfold PrR
  calc _ ≤ ∑ u : α → U, ∑ z : β → Z, ∑ i, (∏ a, pU (u a)) * (∏ b, pZ (z b)) * (if E i u z then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun z _ => ?_))
        have : 0 ≤ (∏ a, pU (u a)) * (∏ b, pZ (z b)) :=
          mul_nonneg (Finset.prod_nonneg (fun a _ => h0U _)) (Finset.prod_nonneg (fun a _ => h0Z _))
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ this
        by_cases hE : ∃ i, E i u z
        · obtain ⟨i, hi⟩ := hE
          rw [if_pos ⟨i, hi⟩]
          calc (1:ℝ) = if E i u z then 1 else 0 := by simp [hi]
            _ ≤ _ := Finset.single_le_sum (f := fun i => if E i u z then (1:ℝ) else 0)
                  (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        · rw [if_neg hE]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    _ = ∑ i, ∑ u : α → U, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) * (if E i u z then (1:ℝ) else 0) := by
        have : ∀ u : α → U, ∑ z : β → Z, ∑ i, (∏ a, pU (u a)) * (∏ b, pZ (z b)) * (if E i u z then (1:ℝ) else 0)
            = ∑ i, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) * (if E i u z then (1:ℝ) else 0) :=
          fun u => Finset.sum_comm
        simp_rw [this]
        exact Finset.sum_comm

end rep

section rep2
variable {Z : Type} [Fintype Z]

lemma err_inner {β : Type} [Fintype β] [DecidableEq β] (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z)
    (h1 : ∑ z, pZ z = 1) (e j : ℕ) (hj : j ≤ e) (T : ℝ) (hT : 0 < T)
    (ι : Fin 3 × Fin (vN e j) → β) (hι : Function.Injective ι) (V₀ : Z → ℂ) :
    ∑ zs : β → Z, (∏ i, pZ (zs i)) *
      (if (2 : ℝ) ^ j * T / 16 / 2 ≤ ‖cmedian (fun l : Fin 3 =>
          (1 / (vN e j : ℂ)) * ∑ b : Fin (vN e j), V₀ (zs (ι (l, b)))) - ∑ z', (pZ z' : ℂ) * V₀ z'‖
        then 1 else 0)
    ≤ min 1 (3 * (2048 * (∑ z, pZ z * ‖V₀ z‖ ^ 2) / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ j) ^ 2) := by
  classical
  letI : MeasurableSpace Z := ⊤
  haveI : MeasurableSingletonClass Z := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hν : 0 ≤ ∑ z, pZ z * ‖V₀ z‖ ^ 2 := Finset.sum_nonneg (fun z _ => by have := h0 z; positivity)
  set ν := ∑ z, pZ z * ‖V₀ z‖ ^ 2 with hνdef
  have hsq : Real.sqrt 2 * ((2 : ℝ) ^ j * T / 16 / 2 / Real.sqrt 2) = (2 : ℝ) ^ j * T / 16 / 2 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have hw : 0 < (2 : ℝ) ^ j * T / 16 / 2 / Real.sqrt 2 := by positivity
  refine le_min ?_ ?_
  · have : ∀ zs : β → Z, (if (2 : ℝ) ^ j * T / 16 / 2 ≤ ‖cmedian (fun l : Fin 3 =>
          (1 / (vN e j : ℂ)) * ∑ b : Fin (vN e j), V₀ (zs (ι (l, b)))) - ∑ z', (pZ z' : ℂ) * V₀ z'‖
        then (1:ℝ) else 0) ≤ 1 := fun zs => by split_ifs <;> norm_num
    calc _ ≤ ∑ zs : β → Z, (∏ i, pZ (zs i)) * 1 :=
          Finset.sum_le_sum (fun zs _ => mul_le_mul_of_nonneg_left (this zs)
            (Finset.prod_nonneg (fun i _ => h0 _)))
      _ = 1 := by
          simp_rw [mul_one]
          rw [sum_pi_prod (fun (_ : β) (x : Z) => pZ x)]; simp [h1]
  · have key := anchor_err (β := β) pZ h0 h1 (vN e j) (vN_pos e j) ι hι V₀ ν
      ((2 : ℝ) ^ j * T / 16 / 2 / Real.sqrt 2) hν hw (var_le pZ h0 h1 V₀)
    rw [hsq] at key
    refine key.trans ?_
    have hp : min 1 (ν / ((vN e j : ℕ) * ((2 : ℝ) ^ j * T / 16 / 2 / Real.sqrt 2) ^ 2))
        ≤ 2048 * ν / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ j := by
      refine (min_le_right _ _).trans (le_of_eq ?_)
      have h2 : ((2:ℝ) ^ e) = 2 ^ (e - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
      have h3 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [vN]
      push_cast
      rw [div_pow, h3, h2]
      field_simp
      ring
    have h0' : 0 ≤ min 1 (ν / ((vN e j : ℕ) * ((2 : ℝ) ^ j * T / 16 / 2 / Real.sqrt 2) ^ 2)) :=
      le_min zero_le_one (by positivity)
    nlinarith [pow_le_pow_left₀ h0' hp 2]

end rep2

structure RepData (e : ℕ) (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] where
  sc : α → ℕ
  hsc : ∀ a, sc a ≤ e
  cnt : ∀ j ≤ e, (Finset.univ.filter (fun a => sc a = j)).card = 32 * 2 ^ j
  π₁ : β → α
  ι : ∀ a, Fin 3 × Fin (vN e (sc a)) → β
  hι : ∀ a, Function.Injective (ι a)
  hπ : ∀ a lb, π₁ (ι a lb) = a

section rep3
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

noncomputable def nuF (pZ : Z → ℝ) (V : U → Z → ℂ) (x : U) : ℝ := ∑ z, pZ z * ‖V x z‖ ^ 2
noncomputable def hF (pZ : Z → ℝ) (V : U → Z → ℂ) (x : U) : ℂ := ∑ z, (pZ z : ℂ) * V x z

lemma anchor_level {e : ℕ} (D : RepData e α β) (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h1U : ∑ u, pU u = 1) (h0Z : ∀ z, 0 ≤ pZ z) (h1Z : ∑ z, pZ z = 1) (V : U → Z → ℂ)
    (T : ℝ) (hT : 0 < T) (a : α) :
    PrR pU pZ (fun u z => (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤
        ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖)
      ≤ ∑ x, pU x * min 1 (3 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ (D.sc a)) ^ 2) := by
  classical
  unfold PrR
  have step : ∀ u : α → U, ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) *
        (if (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤
          ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖ then (1:ℝ) else 0)
      ≤ (∏ a, pU (u a)) * min 1 (3 * (2048 * nuF pZ V (u a) / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ (D.sc a)) ^ 2) := by
    intro u
    have := err_inner (β := β) pZ h0Z h1Z e (D.sc a) (D.hsc a) T hT (D.ι a) (D.hι a) (V (u a))
    have e1 : ∀ z : β → Z, lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)
        = cmedian (fun l : Fin 3 => (1 / (vN e (D.sc a) : ℂ)) * ∑ b : Fin (vN e (D.sc a)), V (u a) (z (D.ι a (l, b))))
          - ∑ z', (pZ z' : ℂ) * V (u a) z' := by
      intro z
      simp only [lamA, valsOf, D.hπ, hF]
    simp only [e1]
    calc _ = (∏ a, pU (u a)) * ∑ z : β → Z, (∏ b, pZ (z b)) *
          (if (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤ ‖(cmedian (fun l : Fin 3 =>
            (1 / (vN e (D.sc a) : ℂ)) * ∑ b : Fin (vN e (D.sc a)), V (u a) (z (D.ι a (l, b)))))
            - ∑ z', (pZ z' : ℂ) * V (u a) z'‖ then (1:ℝ) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z _ => by ring)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun a _ => h0U _))
          simpa only [nuF] using this
  refine (Finset.sum_le_sum (fun u _ => step u)).trans (le_of_eq ?_)
  exact marg_one pU h1U a (fun x => min 1 (3 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ (D.sc a)) ^ 2))

end rep3

section rep4
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma sum_sc {e : ℕ} (D : RepData e α β) (f : ℕ → ℝ) :
    ∑ a, f (D.sc a) = ∑ j ∈ Finset.range (e + 1), (32 * 2 ^ j : ℝ) * f j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α)) (t := Finset.range (e + 1))
    (g := D.sc) (fun a _ => Finset.mem_range.2 (Nat.lt_succ_of_le (D.hsc a)))]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl (g := fun _ => f j) (fun a ha => by rw [(Finset.mem_filter.1 ha).2]),
    Finset.sum_const, D.cnt j hj', nsmul_eq_mul]
  push_cast; ring

lemma err_bound {e : ℕ} (D : RepData e α β) (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h1U : ∑ u, pU u = 1) (h0Z : ∀ z, 0 ≤ pZ z) (h1Z : ∑ z, pZ z = 1) (V : U → Z → ℂ)
    (T : ℝ) (hT : 0 < T) (hν : ∑ x, pU x * nuF pZ V x ≤ 2 ^ e * T ^ 2) :
    PrR pU pZ (fun u z => ∃ a, (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤
        ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖) ≤ 32 * 18 * 2048 / 2 ^ 32 := by
  have h1 := PrR_union pU pZ h0U h0Z (fun (a : α) (u : α → U) (z : β → Z) => (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤
        ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖)
  refine h1.trans ?_
  refine (Finset.sum_le_sum (fun a _ => anchor_level D pU pZ h0U h1U h0Z h1Z V T hT a)).trans ?_
  rw [Finset.sum_comm]
  have hpt : ∀ x, ∑ a, pU x * min 1 (3 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ (D.sc a)) ^ 2)
      ≤ pU x * (32 * 18 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2))) := by
    intro x
    rw [← Finset.mul_sum, sum_sc D (fun j => min 1 (3 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ j) ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ (h0U x)
    have hx : 0 ≤ 2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2) := by
      have : 0 ≤ nuF pZ V x := Finset.sum_nonneg (fun z _ => by have := h0Z z; positivity)
      positivity
    have := dyadic_sum (e + 1) _ hx
    calc _ = 32 * ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j *
          min 1 (3 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2) / 2 ^ j) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ _ := by linarith
  refine (Finset.sum_le_sum (fun x _ => hpt x)).trans ?_
  have : ∑ x, pU x * (32 * 18 * (2048 * nuF pZ V x / (2 ^ 32 * 2 ^ e * T ^ 2)))
      = 32 * 18 * 2048 / (2 ^ 32 * 2 ^ e * T ^ 2) * ∑ x, pU x * nuF pZ V x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [this]
  have hden : (0:ℝ) < 2 ^ 32 * 2 ^ e * T ^ 2 := by positivity
  calc _ ≤ 32 * 18 * 2048 / (2 ^ 32 * 2 ^ e * T ^ 2) * (2 ^ e * T ^ 2) :=
        mul_le_mul_of_nonneg_left hν (by positivity)
    _ = _ := by field_simp

end rep4

section rep5
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma PrR_u (pU : U → ℝ) (pZ : Z → ℝ) (h1Z : ∑ z, pZ z = 1) (E : (α → U) → Prop) :
    PrR (β := β) pU pZ (fun u _ => E u)
      = ∑ u : α → U, (∏ a, pU (u a)) * (open Classical in if E u then (1:ℝ) else 0) := by
  classical
  unfold PrR
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have : ∑ z : β → Z, (∏ a, pU (u a)) * (∏ b, pZ (z b)) * (if E u then (1:ℝ) else 0)
      = (∏ a, pU (u a)) * (if E u then (1:ℝ) else 0) * ∑ z : β → Z, ∏ b, pZ (z b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [this, sum_pi_prod (fun (_ : β) (x : Z) => pZ x)]
  simp [h1Z]

lemma strong_bound {e : ℕ} (D : RepData e α β) (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h1U : ∑ u, pU u = 1) (h0Z : ∀ z, 0 ≤ pZ z) (h1Z : ∑ z, pZ z = 1) (V : U → Z → ℂ)
    (T : ℝ) (hT : 0 < T) :
    PrR (β := β) pU pZ (fun u _ => ∃ a, (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖)
      ≤ 65536 * (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / T ^ 2 := by
  classical
  rw [PrR_u pU pZ h1Z]
  -- union bound over anchors, in u only
  have hun : ∀ u : α → U, (@ite ℝ (∃ a, (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖)
        (Classical.propDecidable _) 1 0)
      ≤ ∑ a, (if (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖ then (1:ℝ) else 0) := by
    intro u
    by_cases hE : ∃ a, (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖
    · obtain ⟨a, ha⟩ := hE
      rw [if_pos ⟨a, ha⟩]
      calc (1:ℝ) = if (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖ then 1 else 0 := by simp [ha]
        _ ≤ _ := Finset.single_le_sum (f := fun a => if (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖ then (1:ℝ) else 0)
              (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
    · rw [if_neg hE]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  calc _ ≤ ∑ u : α → U, (∏ a, pU (u a)) * ∑ a, (if (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖ then (1:ℝ) else 0) :=
        Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hun u)
          (Finset.prod_nonneg (fun a _ => h0U _)))
    _ = ∑ a, ∑ x, pU x * (if (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V x‖ then (1:ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => marg_one pU h1U a
          (fun x => if (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V x‖ then (1:ℝ) else 0))
    _ ≤ ∑ a, (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / ((2:ℝ) ^ (D.sc a) * T / 32) ^ 2 := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hc : (0:ℝ) < (2:ℝ) ^ (D.sc a) * T / 32 := by positivity
        rw [Finset.sum_div]
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [mul_div_assoc (pU x) (‖hF pZ V x‖ ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (h0U x)
        split_ifs with hx
        · rw [le_div_iff₀ (by positivity)]
          nlinarith
        · positivity
    _ ≤ _ := by
        rw [sum_sc D (fun j => (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / ((2:ℝ) ^ j * T / 32) ^ 2)]
        have hW : 0 ≤ ∑ x, pU x * ‖hF pZ V x‖ ^ 2 := Finset.sum_nonneg (fun x _ => by have := h0U x; positivity)
        calc _ = (32768 * (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / T ^ 2) * ∑ j ∈ Finset.range (e + 1), (1 / 2 ^ j : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              field_simp
              ring
          _ ≤ (32768 * (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / T ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left (by have := sum_geometric_two_le (e + 1); simpa only [one_div_pow] using this) (by positivity)
          _ = _ := by ring

end rep5

section rep6
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma nostrong_bound {e : ℕ} (D : RepData e α β) (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h1U : ∑ u, pU u = 1) (h1Z : ∑ z, pZ z = 1) (V : U → Z → ℂ)
    (T : ℝ) (hT : 0 < T) (hF1 : T ≤ ∑ x, pU x * ‖hF pZ V x‖)
    (hF2 : ∑ x, pU x * ‖hF pZ V x‖ ^ 2 ≤ 2 ^ e * T ^ 2) :
    PrR (β := β) pU pZ (fun u _ => ∀ a, ¬ ((2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V (u a)‖))
      ≤ Real.exp (-20) := by
  classical
  rw [PrR_u pU pZ h1Z]
  set q : ℕ → ℝ := fun j => ∑ x, pU x * (if (2:ℝ) ^ j * T / 8 ≤ ‖hF pZ V x‖ then (1:ℝ) else 0) with hq
  have h1 : ∑ u : α → U, (∏ a, pU (u a)) * (open Classical in if ∀ a, ¬ ((2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V (u a)‖) then (1:ℝ) else 0)
      = ∏ a, (1 - q (D.sc a)) := by
    have := sum_pi_prod (fun (a : α) (x : U) => pU x * (if ¬ ((2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V x‖) then (1:ℝ) else 0))
    have e1 : ∀ a, ∑ x, pU x * (if ¬ ((2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V x‖) then (1:ℝ) else 0) = 1 - q (D.sc a) := by
      intro a
      simp only [hq]
      have : ∀ x, pU x * (if ¬ ((2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V x‖) then (1:ℝ) else 0)
          = pU x - pU x * (if (2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V x‖ then (1:ℝ) else 0) := by
        intro x; split_ifs <;> simp_all
      simp_rw [this, Finset.sum_sub_distrib, h1U]
    simp_rw [e1] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_boole]
    simp
  have hq0 : ∀ j, q j ≤ 1 := by
    intro j
    calc q j ≤ ∑ x, pU x * 1 := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (by split_ifs <;> norm_num) (h0U x))
      _ = 1 := by simp [h1U]
  have hq1 : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg (fun x _ => mul_nonneg (h0U x) (by split_ifs <;> norm_num))
  calc _ = ∏ a, (1 - q (D.sc a)) := by convert h1
    _ ≤ ∏ a, Real.exp (- q (D.sc a)) :=
        Finset.prod_le_prod (fun a _ => by linarith [hq0 (D.sc a)])
          (fun a _ => by linarith [Real.add_one_le_exp (- q (D.sc a))])
    _ = Real.exp (- ∑ a, q (D.sc a)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ Real.exp (-20) := by
        apply Real.exp_le_exp.2
        rw [sum_sc D q]
        have hphi := phi_exp (U := U) e pU h0U h1U (fun x => ‖hF pZ V x‖ / T) (fun x => by positivity)
          (by
            have : ∑ x, pU x * (‖hF pZ V x‖ / T) = (∑ x, pU x * ‖hF pZ V x‖) / T := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
            rw [this, le_div_iff₀ hT]; linarith)
          (by
            have : ∑ x, pU x * (‖hF pZ V x‖ / T) ^ 2 = (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / T ^ 2 := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
            rw [this, div_le_iff₀ (by positivity)]; linarith)
        have hqq : ∀ j, q j = ∑ u, pU u * (if (2:ℝ) ^ j / 8 ≤ ‖hF pZ V u‖ / T then 1 else 0) := by
          intro j
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have : ((2:ℝ) ^ j / 8 ≤ ‖hF pZ V x‖ / T) ↔ ((2:ℝ) ^ j * T / 8 ≤ ‖hF pZ V x‖) := by
            rw [le_div_iff₀ hT]; constructor <;> intro h <;> linarith
          simp only [this]
        have : ∑ j ∈ Finset.range (e + 1), (32 * 2 ^ j : ℝ) * q j
            = 32 * ∑ j ∈ Finset.range (e + 1), (2:ℝ) ^ j * ∑ u, pU u * (if (2:ℝ) ^ j / 8 ≤ ‖hF pZ V u‖ / T then 1 else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [hqq j]; ring)
        rw [this]; linarith

end rep6

lemma jensen_sq {Z : Type} [Fintype Z] (pZ : Z → ℝ) (h0 : ∀ z, 0 ≤ pZ z) (h1 : ∑ z, pZ z = 1)
    (V₀ : Z → ℂ) :
    ‖∑ z', (pZ z' : ℂ) * V₀ z'‖ ^ 2 ≤ ∑ z, pZ z * ‖V₀ z‖ ^ 2 := by
  set h : ℂ := ∑ z', (pZ z' : ℂ) * V₀ z' with hh
  have hin : ∑ z, pZ z * inner ℝ (V₀ z) h = ‖h‖ ^ 2 := by
    have : ∑ z, pZ z * inner ℝ (V₀ z) h = inner ℝ (∑ z, pZ z • V₀ z) h := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [real_inner_smul_left]
    rw [this]
    have h2 : ∑ z, pZ z • V₀ z = h := by
      rw [hh]; simp [Complex.real_smul]
    rw [h2, real_inner_self_eq_norm_sq]
  have : ∀ z, pZ z * ‖V₀ z - h‖ ^ 2 =
      pZ z * ‖V₀ z‖ ^ 2 - 2 * (pZ z * inner ℝ (V₀ z) h) + pZ z * ‖h‖ ^ 2 := by
    intro z; rw [norm_sub_sq_real]; ring
  have hnn : 0 ≤ ∑ z, pZ z * ‖V₀ z - h‖ ^ 2 :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (h0 z) (by positivity))
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hin, ← Finset.sum_mul, h1] at hnn
  nlinarith [sq_nonneg ‖h‖]

section rep7
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma PrR_or (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u) (h0Z : ∀ z, 0 ≤ pZ z)
    (E E' F : (α → U) → (β → Z) → Prop) (h : ∀ u z, F u z → E u z ∨ E' u z) :
    PrR pU pZ F ≤ PrR pU pZ E + PrR pU pZ E' := by
  have h1 := PrR_mono pU pZ h0U h0Z F (fun u z => ∃ b : Bool, (if b then E u z else E' u z)) (by
    intro u z hF
    rcases h u z hF with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩)
  have h2 := PrR_union pU pZ h0U h0Z (fun (b : Bool) u z => if b then E u z else E' u z)
  refine h1.trans (h2.trans ?_)
  rw [Fintype.sum_bool]
  simp

noncomputable def posR {e : ℕ} (D : RepData e α β) (V : U → Z → ℂ) (T : ℝ)
    (u : α → U) (z : β → Z) : Prop :=
  ∃ a, (2:ℝ) ^ (D.sc a) * T / 16 ≤ ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a‖

lemma sound_rep {e : ℕ} (D : RepData e α β) (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h1U : ∑ u, pU u = 1) (h0Z : ∀ z, 0 ≤ pZ z) (h1Z : ∑ z, pZ z = 1) (V : U → Z → ℂ)
    (T : ℝ) (hT : 0 < T) (hν : ∑ x, pU x * nuF pZ V x ≤ 2 ^ e * T ^ 2)
    (hW : ∑ x, pU x * ‖hF pZ V x‖ ^ 2 ≤ (2:ℝ) ^ (-28 : ℤ) * T ^ 2) :
    PrR pU pZ (posR D V T) ≤ 1 / 256 := by
  have hE := err_bound D pU pZ h0U h1U h0Z h1Z V T hT hν
  have hS := strong_bound D pU pZ h0U h1U h0Z h1Z V T hT
  have hS' : 65536 * (∑ x, pU x * ‖hF pZ V x‖ ^ 2) / T ^ 2 ≤ 1 / 4096 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2:ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 := by norm_num [zpow_neg]
    rw [this] at hW; nlinarith
  have := PrR_or pU pZ h0U h0Z
    (fun u z => ∃ a, (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤
        ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖)
    (fun u _ => ∃ a, (2:ℝ) ^ (D.sc a) * T / 32 ≤ ‖hF pZ V (u a)‖) (posR D V T) (by
      intro u z ⟨a, ha⟩
      by_cases hc : (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤ ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖
      · exact Or.inl ⟨a, hc⟩
      · right; refine ⟨a, ?_⟩
        push_neg at hc
        have := norm_sub_norm_le (lamA e D.sc D.ι (valsOf V D.π₁ u z) a) (hF pZ V (u a))
        have h3 := norm_sub_norm_le (lamA e D.sc D.ι (valsOf V D.π₁ u z) a) (hF pZ V (u a))
        linarith [norm_sub_rev (lamA e D.sc D.ι (valsOf V D.π₁ u z) a) (hF pZ V (u a)),
          abs_le.1 (abs_norm_sub_norm_le (lamA e D.sc D.ι (valsOf V D.π₁ u z) a) (hF pZ V (u a)))])
  refine this.trans ?_
  have : (32 * 18 * 2048 / 2 ^ 32 : ℝ) ≤ 1 / 512 := by norm_num
  linarith

end rep7

lemma exp_neg20_le : Real.exp (-20) ≤ 1 / 512 := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h2 : (2:ℝ) ^ 20 ≤ Real.exp 20 := by
    have : Real.exp 20 = Real.exp 1 ^ 20 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (by norm_num) h1 20
  rw [Real.exp_neg, ← one_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

section rep8
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma compl_rep {e : ℕ} (D : RepData e α β) (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u)
    (h1U : ∑ u, pU u = 1) (h0Z : ∀ z, 0 ≤ pZ z) (h1Z : ∑ z, pZ z = 1) (V : U → Z → ℂ)
    (T : ℝ) (hT : 0 < T) (hν : ∑ x, pU x * nuF pZ V x ≤ 2 ^ e * T ^ 2)
    (hF1 : T ≤ ∑ x, pU x * ‖hF pZ V x‖) :
    PrR pU pZ (fun u z => ¬ posR D V T u z) ≤ 1 / 256 := by
  have hF2 : ∑ x, pU x * ‖hF pZ V x‖ ^ 2 ≤ 2 ^ e * T ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (h0U x))) hν
    exact jensen_sq pZ h0Z h1Z (V x)
  have hE := err_bound D pU pZ h0U h1U h0Z h1Z V T hT hν
  have hS := nostrong_bound D pU pZ h0U h1U h1Z V T hT hF1 hF2
  have := PrR_or pU pZ h0U h0Z
    (fun u _ => ∀ a, ¬ ((2:ℝ) ^ (D.sc a) * T / 8 ≤ ‖hF pZ V (u a)‖))
    (fun u z => ∃ a, (2:ℝ) ^ (D.sc a) * T / 16 / 2 ≤
        ‖lamA e D.sc D.ι (valsOf V D.π₁ u z) a - hF pZ V (u a)‖)
    (fun u z => ¬ posR D V T u z) (by
      intro u z hn
      by_contra hc
      push Not at hc
      obtain ⟨⟨a, ha⟩, hb⟩ := hc
      apply hn
      refine ⟨a, ?_⟩
      have h3 := hb a
      have h4 := norm_sub_norm_le (hF pZ V (u a)) (lamA e D.sc D.ι (valsOf V D.π₁ u z) a)
      rw [norm_sub_rev] at h4
      have hp : (0:ℝ) < 2 ^ (D.sc a) * T := by positivity
      linarith)
  refine this.trans ?_
  have : (32 * 18 * 2048 / 2 ^ 32 : ℝ) ≤ 1 / 512 := by norm_num
  linarith [exp_neg20_le]

end rep8

section maj
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma PrR_nonneg (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u) (h0Z : ∀ z, 0 ≤ pZ z)
    (E : (α → U) → (β → Z) → Prop) : 0 ≤ PrR pU pZ E := by
  classical
  unfold PrR
  refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun z _ => ?_))
  have : 0 ≤ (∏ a, pU (u a)) * (∏ b, pZ (z b)) :=
    mul_nonneg (Finset.prod_nonneg (fun a _ => h0U _)) (Finset.prod_nonneg (fun a _ => h0Z _))
  exact mul_nonneg this (by split_ifs <;> norm_num)

lemma maj_pt (E : Fin 5 → Prop) [DecidablePred E] :
    (if 3 ≤ (Finset.univ.filter E).card then (1:ℝ) else 0)
      ≤ ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)), ∏ r ∈ S, (if E r then (1:ℝ) else 0) := by
  have hnn : ∀ S : Finset (Fin 5), 0 ≤ ∏ r ∈ S, (if E r then (1:ℝ) else 0) :=
    fun S => Finset.prod_nonneg (fun r _ => by split_ifs <;> norm_num)
  by_cases h : 3 ≤ (Finset.univ.filter E).card
  · rw [if_pos h]
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h
    have h1 : ∏ r ∈ S, (if E r then (1:ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro r hr
      have := (Finset.mem_filter.1 (hS hr)).2
      simp [this]
    calc (1:ℝ) = ∏ r ∈ S, (if E r then (1:ℝ) else 0) := h1.symm
      _ ≤ _ := Finset.single_le_sum (f := fun S => ∏ r ∈ S, (if E r then (1:ℝ) else 0))
            (fun S _ => hnn S) (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩)
  · rw [if_neg h]; exact Finset.sum_nonneg (fun S _ => hnn S)

end maj

section maj2
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

lemma maj_bound (pU : U → ℝ) (pZ : Z → ℝ) (h0U : ∀ u, 0 ≤ pU u) (h1U : ∑ u, pU u = 1)
    (h0Z : ∀ z, 0 ≤ pZ z) (h1Z : ∑ z, pZ z = 1) (E : (α → U) → (β → Z) → Prop) (p : ℝ)
    (hE : PrR pU pZ E ≤ p) :
    (open Classical in
    ∑ u : Fin 5 → α → U, ∑ z : Fin 5 → β → Z,
      (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) *
        (if 3 ≤ (Finset.univ.filter (fun r : Fin 5 => E (u r) (z r))).card then (1:ℝ) else 0))
      ≤ 10 * p ^ 3 := by
  classical
  have hp : 0 ≤ p := le_trans (PrR_nonneg pU pZ h0U h0Z E) hE
  have hw : ∀ (u : Fin 5 → α → U) (z : Fin 5 → β → Z),
      0 ≤ (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) := fun u z =>
    mul_nonneg (Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun a _ => h0U _)))
      (Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun a _ => h0Z _)))
  calc _ ≤ ∑ u : Fin 5 → α → U, ∑ z : Fin 5 → β → Z,
        ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)),
        (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) *
          (∏ r ∈ S, if E (u r) (z r) then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun z _ => ?_))
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (maj_pt (fun r => E (u r) (z r))) (hw u z)
    _ = ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)),
        ∑ u : Fin 5 → α → U, ∑ z : Fin 5 → β → Z,
        (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) *
          (∏ r ∈ S, if E (u r) (z r) then (1:ℝ) else 0) := by
        have : ∀ u : Fin 5 → α → U, ∑ z : Fin 5 → β → Z, ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)),
            (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) * (∏ r ∈ S, if E (u r) (z r) then (1:ℝ) else 0)
            = ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)), ∑ z : Fin 5 → β → Z,
            (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) * (∏ r ∈ S, if E (u r) (z r) then (1:ℝ) else 0) :=
          fun u => Finset.sum_comm
        simp_rw [this]
        exact Finset.sum_comm
    _ ≤ ∑ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)), p ^ 3 := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        rw [indep_groups (E := fun _ => E) pU pZ h1U h1Z S]
        have hc : S.card = 3 := (Finset.mem_powersetCard.1 hS).2
        calc _ ≤ ∏ r ∈ S, p := Finset.prod_le_prod
              (fun r _ => PrR_nonneg pU pZ h0U h0Z E) (fun r _ => hE)
          _ = p ^ 3 := by rw [Finset.prod_const, hc]
    _ = 10 * p ^ 3 := by
        rw [Finset.sum_const, Finset.card_powersetCard]
        simp [nsmul_eq_mul, Nat.choose]

end maj2

abbrev αR (e : ℕ) : Type := Σ j : Fin (e + 1), Fin (32 * 2 ^ j.val)
abbrev βR (e : ℕ) : Type := Σ j : Fin (e + 1), Fin (32 * 2 ^ j.val) × Fin 3 × Fin (vN e j.val)

lemma card_filter_sc (e j : ℕ) (hj : j ≤ e) :
    (Finset.univ.filter (fun a : αR e => a.1.val = j)).card = 32 * 2 ^ j := by
  classical
  have : (Finset.univ : Finset (Fin (32 * 2 ^ j))).card = 32 * 2 ^ j := by simp
  rw [← this]
  symm
  refine Finset.card_bij (fun i _ => (⟨⟨j, Nat.lt_succ_of_le hj⟩, i⟩ : αR e)) ?_ ?_ ?_
  · intro i _; simp
  · intro i _ i' _ h
    simpa using h
  · intro a ha
    obtain ⟨⟨j', hj'⟩, i⟩ := a
    have : j' = j := (Finset.mem_filter.1 ha).2
    subst this
    exact ⟨i, Finset.mem_univ _, rfl⟩

def repD (e : ℕ) : RepData e (αR e) (βR e) where
  sc a := a.1.val
  hsc a := Nat.lt_succ_iff.1 a.1.2
  cnt := card_filter_sc e
  π₁ b := ⟨b.1, b.2.1⟩
  ι a lb := ⟨a.1, (a.2, lb.1, lb.2)⟩
  hι a x y h := by
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  hπ a lb := rfl

lemma card_βR (e : ℕ) : Fintype.card (βR e) = 96 * 2 ^ 32 * 2 ^ e * (e + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  unfold vN
  rw [Fin.sum_univ_eq_sum_range (fun j => 32 * 2 ^ j * (3 * (2 ^ 32 * 2 ^ (e - j)))) (e + 1)]
  have : ∀ j ∈ Finset.range (e + 1), 32 * 2 ^ j * (3 * (2 ^ 32 * 2 ^ (e - j))) = 96 * 2 ^ 32 * 2 ^ e := by
    intro j hj
    have hj' : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have : 2 ^ e = 2 ^ j * 2 ^ (e - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    rw [this]; ring
  rw [Finset.sum_congr rfl this]
  simp; ring

section final
variable {U Z α β : Type} [Fintype U] [Fintype Z] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

noncomputable def posV {e : ℕ} (D : RepData e α β) (T : ℝ) (vals : β → ℂ) : Prop :=
  ∃ a, (2:ℝ) ^ (D.sc a) * T / 16 ≤ ‖lamA e D.sc D.ι vals a‖

lemma reindex_sum {nU P : ℕ} (σU : Fin 5 × α ≃ Fin nU) (σP : Fin 5 × β ≃ Fin P)
    (Φ : (Fin 5 → α → U) → (Fin 5 → β → Z) → ℝ) :
    ∑ us : Fin nU → U, ∑ zs : Fin P → Z,
      Φ (fun r a => us (σU (r, a))) (fun r b => zs (σP (r, b))) = ∑ u, ∑ z, Φ u z := by
  let EU : (Fin nU → U) ≃ (Fin 5 → α → U) :=
    (Equiv.arrowCongr σU (Equiv.refl U)).symm.trans (Equiv.curry _ _ _)
  let EZ : (Fin P → Z) ≃ (Fin 5 → β → Z) :=
    (Equiv.arrowCongr σP (Equiv.refl Z)).symm.trans (Equiv.curry _ _ _)
  refine Fintype.sum_equiv EU _ _ (fun us => ?_)
  refine Fintype.sum_equiv EZ _ _ (fun zs => ?_)
  rfl

lemma prod_reindex {nU : ℕ} (σU : Fin 5 × α ≃ Fin nU) (pU : U → ℝ) (us : Fin nU → U) :
    ∏ i, pU (us i) = ∏ r, ∏ a, pU (us (σU (r, a))) := by
  rw [← Fintype.prod_prod_type (f := fun x : Fin 5 × α => pU (us (σU x)))]
  exact (Equiv.prod_comp σU (fun i => pU (us i))).symm

end final

end NonadaptiveSFT.Dev.Lemma10

namespace NonadaptiveSFT

open Dev.Lemma10 in
theorem chk_lemma_10 :
    ∀ T κ : ℝ, 0 < T → 1 ≤ κ →
      let e : ℕ := ⌈Real.logb 2 κ⌉₊
      let P : ℕ := 15 * 128 * 2 ^ 30 * 2 ^ e * (1 + e)
      ∃ (nU : ℕ) (π : Fin P → Fin nU) (g : (Fin P → ℂ) → Bool),
        ∀ (U Z : Type) [Fintype U] [Fintype Z] (pU : U → ℝ) (pZ : Z → ℝ),
          (∀ u, 0 ≤ pU u) → ∑ u, pU u = 1 → (∀ z, 0 ≤ pZ z) → ∑ z, pZ z = 1 →
          ∀ V : U → Z → ℂ, ∑ u, ∑ z, pU u * pZ z * ‖V u z‖ ^ 2 ≤ κ * T ^ 2 →
            let h : U → ℂ := fun u => ∑ z, (pZ z : ℂ) * V u z
            let F : ℝ := ∑ u, pU u * ‖h u‖
            let W : ℝ := ∑ u, pU u * ‖h u‖ ^ 2
            let prob : Bool → ℝ := fun answer =>
              ∑ us : Fin nU → U, ∑ zs : Fin P → Z,
                (∏ i, pU (us i)) * (∏ i, pZ (zs i)) *
                  (if g (fun i => V (us (π i)) (zs i)) = answer then 1 else 0)
            (T ≤ F → prob false < (2 : ℝ) ^ (-20 : ℤ)) ∧
            (W ≤ (2 : ℝ) ^ (-28 : ℤ) * T ^ 2 → prob true < (2 : ℝ) ^ (-20 : ℤ)) := by
  classical
  intro T κ hT hκ e P
  have hκe : κ ≤ (2:ℝ) ^ e := by
    have h1 : Real.logb 2 κ ≤ (e : ℝ) := Nat.le_ceil _
    have h2 : (2:ℝ) ^ (Real.logb 2 κ) = κ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    calc κ = (2:ℝ) ^ (Real.logb 2 κ) := h2.symm
      _ ≤ (2:ℝ) ^ (e : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 ^ e := Real.rpow_natCast _ _
  have hcard : Fintype.card (Fin 5 × βR e) = P := by
    rw [Fintype.card_prod, card_βR]; simp only [P]; simp; ring
  let σP : Fin 5 × βR e ≃ Fin P := Fintype.equivFinOfCardEq hcard
  let σU : Fin 5 × αR e ≃ Fin (Fintype.card (Fin 5 × αR e)) := Fintype.equivFin _
  let D := repD e
  refine ⟨Fintype.card (Fin 5 × αR e), fun i => σU ((σP.symm i).1, D.π₁ (σP.symm i).2),
    fun vals => decide (3 ≤ (Finset.univ.filter (fun r : Fin 5 => posV D T (fun b => vals (σP (r, b))))).card), ?_⟩
  intro U Z _ _ pU pZ h0U h1U h0Z h1Z V hV h F W prob
  have hν : ∑ x, pU x * nuF pZ V x ≤ 2 ^ e * T ^ 2 := by
    have : ∑ x, pU x * nuF pZ V x = ∑ u, ∑ z, pU u * pZ z * ‖V u z‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [nuF, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [this]
    refine hV.trans ?_
    exact mul_le_mul_of_nonneg_right hκe (by positivity)
  let Φ : Bool → (Fin 5 → αR e → U) → (Fin 5 → βR e → Z) → ℝ := fun ans u z =>
    (∏ r, ∏ a, pU (u r a)) * (∏ r, ∏ b, pZ (z r b)) *
      (if decide (3 ≤ (Finset.univ.filter (fun r : Fin 5 => posR D V T (u r) (z r))).card) = ans
        then 1 else 0)
  have key : ∀ ans, prob ans = ∑ u, ∑ z, Φ ans u z := by
    intro ans
    show ∑ us : Fin (Fintype.card (Fin 5 × αR e)) → U, ∑ zs : Fin P → Z, _ = _
    rw [← reindex_sum σU σP (Φ ans)]
    refine Finset.sum_congr rfl (fun us _ => Finset.sum_congr rfl (fun zs _ => ?_))
    simp only [Φ]
    rw [prod_reindex σU pU us, prod_reindex σP pZ zs]
    congr 2
    simp only [Equiv.symm_apply_apply]
    rfl
  have hw : ∀ (u : Fin 5 → αR e → U) (z : Fin 5 → βR e → Z),
      0 ≤ (∏ r, ∏ a, pU (u r a)) * (∏ r, ∏ b, pZ (z r b)) := fun u z =>
    mul_nonneg (Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun a _ => h0U _)))
      (Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun a _ => h0Z _)))
  have hcs : ∀ (u : Fin 5 → αR e → U) (z : Fin 5 → βR e → Z),
      (Finset.univ.filter (fun r : Fin 5 => posR D V T (u r) (z r))).card +
      (Finset.univ.filter (fun r : Fin 5 => ¬ posR D V T (u r) (z r))).card = 5 := by
    intro u z
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (fun r : Fin 5 => posR D V T (u r) (z r))
    simpa using this
  refine ⟨fun hF' => ?_, fun hW' => ?_⟩
  · rw [key false]
    have hrep := compl_rep D pU pZ h0U h1U h0Z h1Z V T hT hν hF'
    have hm := maj_bound pU pZ h0U h1U h0Z h1Z (fun u z => ¬ posR D V T u z) (1 / 256) hrep
    calc _ ≤ ∑ u : Fin 5 → αR e → U, ∑ z : Fin 5 → βR e → Z,
          (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) *
            (if 3 ≤ (Finset.univ.filter (fun r : Fin 5 => ¬ posR D V T (u r) (z r))).card then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun z _ => ?_))
          refine mul_le_mul_of_nonneg_left ?_ (hw u z)
          have := hcs u z
          by_cases hc : 3 ≤ (Finset.univ.filter (fun r : Fin 5 => ¬ posR D V T (u r) (z r))).card
          · rw [if_pos hc]; split_ifs <;> norm_num
          · rw [if_neg hc]
            have h3 : 3 ≤ (Finset.univ.filter (fun r : Fin 5 => posR D V T (u r) (z r))).card := by omega
            simp [h3]
      _ ≤ 10 * (1 / 256) ^ 3 := by convert hm
      _ < _ := by norm_num [zpow_neg]
  · rw [key true]
    have hrep := sound_rep D pU pZ h0U h1U h0Z h1Z V T hT hν hW'
    have hm := maj_bound pU pZ h0U h1U h0Z h1Z (posR D V T) (1 / 256) hrep
    calc _ ≤ ∑ u : Fin 5 → αR e → U, ∑ z : Fin 5 → βR e → Z,
          (∏ g, ∏ a, pU (u g a)) * (∏ g, ∏ b, pZ (z g b)) *
            (if 3 ≤ (Finset.univ.filter (fun r : Fin 5 => posR D V T (u r) (z r))).card then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun z _ => ?_))
          refine mul_le_mul_of_nonneg_left ?_ (hw u z)
          by_cases hc : 3 ≤ (Finset.univ.filter (fun r : Fin 5 => posR D V T (u r) (z r))).card
          · simp [hc]
          · simp [hc]
      _ ≤ 10 * (1 / 256) ^ 3 := by convert hm
      _ < _ := by norm_num [zpow_neg]

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_lemma_10 := @NonadaptiveSFT.chk_lemma_10
