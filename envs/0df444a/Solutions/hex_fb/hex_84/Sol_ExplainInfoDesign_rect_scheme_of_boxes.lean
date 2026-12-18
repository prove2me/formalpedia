-- Prove2me | solution 1 for ExplainInfoDesign.rect_scheme_of_boxes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:40.522941+00:00
-- url     : https://prove2.me/submissions/91c003d8-b1d5-4605-afd8-b7108c2ec038

import Mathlib
import Theorems.hex_d8.hex_ce.Thm_ExplainInfoDesign_box_partition_kd
open MeasureTheory Set ExplainInfoDesign

namespace RSHelp

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  rw [← h]
  exact Finset.single_le_sum (f := fun i => π.sig i θ) (fun i _ => π.sig_nonneg i θ)
    (Finset.mem_univ s)

lemma sig_integrable {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F := by
  refine (integrable_const (1 : ℝ)).mono' (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma sigProb_nonneg {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

lemma sum_sigProb {K : ℕ} (F : Measure E) [IsProbabilityMeasure F] (π : Scheme E K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  rw [← integral_finsetSum _ (fun s _ => sig_integrable F π s)]
  simp [π.sum_sig]

lemma postMean_mem [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (π : Scheme E K) (s : Fin K)
    (hp : 0 < sigProb F π s) : postMean F π s ∈ Θ := by
  set f : E → NNReal := fun θ => Real.toNNReal (π.sig s θ) with hf
  have hfm : Measurable f := (π.measurable_sig s).real_toNNReal
  set μ : Measure E := F.withDensity (fun θ => (f θ : ENNReal)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (sig_integrable F π s).hasFiniteIntegral
  have hint : ∫ θ, θ ∂μ = ∫ θ, π.sig s θ • θ ∂F := by
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [hf, NNReal.smul_def, Real.coe_toNNReal _ (π.sig_nonneg s θ)]
  have hmass : (μ univ).toReal = sigProb F π s := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sigProb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.sig_nonneg s))
      (π.measurable_sig s).aestronglyMeasurable]
    congr 1
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    simp at hmass
    linarith
  have hae : ∀ᵐ θ ∂μ, θ ∈ Θ := by
    rw [hμ, ae_withDensity_iff (by fun_prop)]
    have : ∀ᵐ θ ∂F, θ ∈ Θ := by
      rw [ae_iff]; exact hF
    filter_upwards [this] with θ h _ using h
  have hbdd : ∃ C, ∀ θ ∈ Θ, ‖θ‖ ≤ C := hΘk.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hbdd
  have hiμ : Integrable (fun θ : E => θ) μ := by
    refine Integrable.of_bound (C := C) aestronglyMeasurable_id ?_
    filter_upwards [hae] with θ h using hC θ h
  haveI : NeZero μ := ⟨hμ0⟩
  have := Convex.average_mem hΘc hΘk.isClosed hae hiμ
  rw [average_eq, hint, measureReal_def, hmass] at this
  exact this

end


lemma box_integral_coord {m : ℕ} (a b : Fin m → ℝ) (hab : a ≤ b) (k : Fin m) :
    ∫ θ in univ.pi (fun j => Ioc (a j) (b j)), θ k =
      (∏ j, (b j - a j)) * ((a k + b k) / 2) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  have hfun : (fun θ : Fin m → ℝ => θ k) =
      fun θ => ∏ j, (fun (j : Fin m) (x : ℝ) => if j = k then x else 1) j (θ j) := by
    funext θ; simp [Finset.prod_ite_eq']
  rw [hfun, integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ => ℝ)
    (fun (j : Fin m) (x : ℝ) => if j = k then x else 1)]
  have h2 : ∀ j, ∫ x, (if j = k then x else 1) ∂(volume.restrict (Ioc (a j) (b j))) =
      (b j - a j) * (if j = k then (a k + b k) / 2 else 1) := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [if_true]
      rw [← intervalIntegral.integral_of_le (hab j), integral_id]
      ring
    · simp only [hj, if_false, integral_const, smul_eq_mul, mul_one]
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (hab j)]
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

lemma box_mean {m : ℕ} (a b : Fin m → ℝ) (hab : a ≤ b) (hpos : 0 < ∏ k, (b k - a k)) :
    (volume.real (univ.pi (fun j => Ioc (a j) (b j))))⁻¹ •
      ∫ θ in univ.pi (fun j => Ioc (a j) (b j)), θ = (1 / 2 : ℝ) • (a + b) := by
  have hvol : volume.real (univ.pi (fun j => Ioc (a j) (b j))) = ∏ k, (b k - a k) := by
    rw [measureReal_def, Real.volume_pi_Ioc_toReal hab]
  funext k
  have hint : ∀ i, Integrable (fun θ : Fin m → ℝ => θ i)
      (volume.restrict (univ.pi (fun j => Ioc (a j) (b j)))) := by
    intro i
    exact ((continuous_apply i).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun j => isCompact_Icc (a := a j) (b := b j))).mono_set
      (pi_mono fun j _ => Ioc_subset_Icc_self)
  rw [Pi.smul_apply, eval_integral hint, box_integral_coord a b hab k, hvol, smul_eq_mul]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp


end RSHelp

open RSHelp in
theorem solution (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ)
    (hu : IsUtility (cube m) u) (K : ℕ) {ι : Type*} (S : Finset ι) (a b : ι → Fin m → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i ≤ b i) (h1 : ∀ i ∈ S, b i ≤ 1)
    (g : ι → Fin m → ℤ) (hinj : Set.InjOn g S)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin m, g i k < g j k → b i k ≤ a j k)
    (hK : max 1 ((2 * m + 1) * S.card) ≤ K) :
    ∃ πr : Scheme (Fin m → ℝ) K, IsRectangular πr ∧
      ∑ i ∈ S, (∏ k, (b i k - a i k)) * u ((1 / 2 : ℝ) • (a i + b i)) ≤
        expUtil (unifCube m) u πr := by
  classical
  obtain ⟨N, R, hN, hbox, hsub, huniq, hD⟩ :=
    box_partition_kd m hm S a b h0 hab h1 g hinj hsep
  have hNK : N ≤ K := hN.trans hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  let R' : Fin K → Set (Fin m → ℝ) := fun s => if h : s.val < N then R ⟨s.val, h⟩ else ∅
  have hR'cast : ∀ j : Fin N, R' (Fin.castLE hNK j) = R j := by
    intro j; simp [R', j.isLt]
  have hR'box : ∀ s, IsBox (R' s) := by
    intro s
    by_cases h : s.val < N
    · simp only [R', h, dif_pos]; exact hbox _
    · simp only [R', h, dif_neg, not_false_eq_true]
      refine ⟨fun _ => ∅, fun _ => ordConnected_empty, ?_⟩
      exact (univ_pi_eq_empty (i := ⟨0, hm⟩) rfl).symm
  have hR'sub : ∀ s, R' s ⊆ cube m := by
    intro s
    by_cases h : s.val < N
    · simp only [R', h, dif_pos]; exact hsub _
    · simp [R', h]
  have hR'meas : ∀ s, MeasurableSet (R' s) := by
    intro s
    obtain ⟨I, hI, hEq⟩ := hR'box s
    rw [hEq]
    exact MeasurableSet.univ_pi fun k => (hI k).measurableSet
  have hR'uniq : ∀ θ ∈ cube m, ∃! s, θ ∈ R' s := by
    intro θ hθ
    obtain ⟨j, hj, hj'⟩ := huniq θ hθ
    refine ⟨Fin.castLE hNK j, by show θ ∈ R' _; rw [hR'cast]; exact hj, ?_⟩
    intro s hs
    by_cases h : s.val < N
    · have h2 : θ ∈ R ⟨s.val, h⟩ := by simpa [R', h] using hs
      have h3 := hj' _ h2
      ext; simp [← h3]
    · simp [R', h] at hs
  have hcubeM : MeasurableSet (cube m) := measurableSet_Icc
  let sigf : Fin K → (Fin m → ℝ) → ℝ := fun s θ =>
    if θ ∈ cube m then (R' s).indicator 1 θ else (if s.val = 0 then 1 else 0)
  have sigf_nonneg : ∀ s θ, 0 ≤ sigf s θ := by
    intro s θ
    simp only [sigf]
    split_ifs
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · norm_num
    · norm_num
  have sigf_sum : ∀ θ, ∑ s, sigf s θ = 1 := by
    intro θ
    by_cases hθ : θ ∈ cube m
    · simp only [sigf, hθ, if_true]
      obtain ⟨s, hs, hs'⟩ := hR'uniq θ hθ
      rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro t _ hts
        rw [indicator_of_notMem]
        intro ht; exact hts (hs' t ht)
      · simp
    · simp only [sigf, hθ, if_false]
      rw [Finset.sum_eq_single ⟨0, hK1⟩]
      · simp
      · intro t _ ht
        rw [if_neg]
        intro h; exact ht (Fin.ext h)
      · simp
  let π : Scheme (Fin m → ℝ) K :=
    { sig := sigf
      measurable_sig := fun s => Measurable.ite hcubeM
        (measurable_const.indicator (hR'meas s)) measurable_const
      sig_nonneg := sigf_nonneg
      sum_sig := sigf_sum }
  have hsig_on : ∀ s, ∀ θ ∈ cube m, π.sig s θ = (R' s).indicator 1 θ := by
    intro s θ hθ
    simp [π, sigf, hθ]
  have hprob : ∀ s, sigProb (unifCube m) π s = volume.real (R' s) := by
    intro s
    unfold sigProb unifCube
    rw [setIntegral_congr_fun hcubeM (fun θ hθ => hsig_on s θ hθ),
      integral_indicator_one (hR'meas s), measureReal_restrict_apply (hR'meas s),
      inter_eq_left.mpr (hR'sub s)]
  have hmom : ∀ s, ∫ θ, π.sig s θ • θ ∂(unifCube m) = ∫ θ in R' s, θ := by
    intro s
    unfold unifCube
    have hcongr : ∀ θ ∈ cube m, π.sig s θ • θ = (R' s).indicator (fun x => x) θ := by
      intro θ hθ
      rw [hsig_on s θ hθ]
      by_cases h : θ ∈ R' s <;> simp [indicator, h]
    rw [setIntegral_congr_fun hcubeM hcongr, integral_indicator (hR'meas s),
      Measure.restrict_restrict (hR'meas s), inter_eq_left.mpr (hR'sub s)]
  have hpm : ∀ s, postMean (unifCube m) π s = (volume.real (R' s))⁻¹ • ∫ θ in R' s, θ := by
    intro s
    unfold postMean
    rw [hprob, hmom]
  have : IsFiniteMeasure (unifCube m) := by
    unfold unifCube cube
    exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hnull : unifCube m (cube m)ᶜ = 0 := by
    unfold unifCube
    rw [Measure.restrict_apply hcubeM.compl]
    simp
  have hterm : ∀ s, 0 ≤ sigProb (unifCube m) π s * u (postMean (unifCube m) π s) := by
    intro s
    rcases (sigProb_nonneg (unifCube m) π s).eq_or_lt with h | h
    · rw [← h]; simp
    · have hmem := postMean_mem (cube m) (convex_Icc _ _) isCompact_Icc (unifCube m) hnull π s h
      exact mul_nonneg h.le (hu.mem_Icc _ hmem).1
  refine ⟨π, ⟨R', hR'box, hR'sub, hR'uniq, fun s θ hθ => ?_⟩, ?_⟩
  · rw [hsig_on s θ (hR'sub s hθ)]
    simp [hθ]
  let D : ι → Set (Fin m → ℝ) := fun i => univ.pi (fun k => Ioc (a i k) (b i k))
  let sel : ι → Fin K := fun i =>
    if h : i ∈ S then Fin.castLE hNK (Classical.choose (hD i h)) else ⟨0, hK1⟩
  have hsel : ∀ i ∈ S, R' (sel i) = D i := by
    intro i hi
    simp only [sel, hi, dif_pos]
    rw [hR'cast]
    exact Classical.choose_spec (hD i hi)
  let S' := S.filter (fun i => 0 < ∏ k, (b i k - a i k))
  have hprod_nn : ∀ i ∈ S, 0 ≤ ∏ k, (b i k - a i k) :=
    fun i hi => Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hab i hi k)
  have hS' : ∑ i ∈ S', (∏ k, (b i k - a i k)) * u ((1 / 2 : ℝ) • (a i + b i)) =
      ∑ i ∈ S, (∏ k, (b i k - a i k)) * u ((1 / 2 : ℝ) • (a i + b i)) := by
    apply Finset.sum_filter_of_ne
    intro i hi hne
    exact lt_of_le_of_ne (hprod_nn i hi) (fun h => hne (by rw [← h, zero_mul]))
  have hbmem : ∀ i ∈ S', b i ∈ D i := by
    intro i hi
    rw [Finset.mem_filter] at hi
    intro k _
    refine ⟨?_, le_rfl⟩
    have hne : b i k - a i k ≠ 0 := by
      intro h0'
      have : ∏ k, (b i k - a i k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0'
      linarith [hi.2]
    have := hab i hi.1 k
    exact lt_of_le_of_ne this (fun h => hne (by rw [h, sub_self]))
  have hinj' : Set.InjOn sel S' := by
    intro i hi i' hi' heq
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hi'S : i' ∈ S := (Finset.mem_filter.mp hi').1
    have hDeq : D i = D i' := by rw [← hsel i hiS, ← hsel i' hi'S, heq]
    by_contra hne
    have hg : g i ≠ g i' := fun h => hne (hinj hiS hi'S h)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hg
    have m1 : b i ∈ D i' := hDeq ▸ hbmem i hi
    have m2 : b i' ∈ D i := hDeq.symm ▸ hbmem i' hi'
    rcases lt_or_gt_of_ne hk with h | h
    · have := hsep i hiS i' hi'S k h
      have := (m1 k (mem_univ k)).1
      linarith
    · have := hsep i' hi'S i hiS k h
      have := (m2 k (mem_univ k)).1
      linarith
  have hval : ∀ i ∈ S', (∏ k, (b i k - a i k)) * u ((1 / 2 : ℝ) • (a i + b i)) =
      sigProb (unifCube m) π (sel i) * u (postMean (unifCube m) π (sel i)) := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hpos := (Finset.mem_filter.mp hi).2
    have hvol : volume.real (D i) = ∏ k, (b i k - a i k) := by
      simp only [D]
      rw [measureReal_def, Real.volume_pi_Ioc_toReal (hab i hiS)]
    have hbm := box_mean (a i) (b i) (hab i hiS) hpos
    rw [hpm, hprob, hsel i hiS]
    simp only [D] at hvol ⊢
    rw [hbm, hvol]
  rw [← hS', Finset.sum_congr rfl hval,
    ← Finset.sum_image (f := fun s => sigProb (unifCube m) π s * u (postMean (unifCube m) π s)) hinj']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hterm s)
