-- Prove2me | solution 1 for HitRunGaps.Spectral.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:07:40.042209+00:00
-- url     : https://prove2.me/submissions/e8fdd1f3-65c5-49de-8bd6-fa789a997e46

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

namespace KVAux_B3

variable {n : ℕ}

open HunterPDE.Shared (partialDeriv)

lemma pd_eq (u : Space n → ℝ) (i : Fin n) (x : Space n) :
    partialDeriv u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

lemma pd_contDiff {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (partialDeriv u i) := by
  have : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact this.clm_apply contDiff_const

lemma pd_hasCompactSupport {u : Space n → ℝ} (hu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (partialDeriv u i) :=
  hu.fderiv_apply (𝕜 := ℝ) _

lemma tsupport_pd_subset (u : Space n → ℝ) (i : Fin n) :
    tsupport (partialDeriv u i) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx
  by_contra h
  apply hx
  have : u =ᶠ[𝓝 x] 0 := by
    rw [← notMem_tsupport_iff_eventuallyEq]; exact h
  simp [pd_eq, this.fderiv_eq]

lemma pd_swap {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : Space n) :
    partialDeriv (partialDeriv u j) i x = partialDeriv (partialDeriv u i) j x := by
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hs : IsSymmSndFDerivAt ℝ u x := hu.contDiffAt.isSymmSndFDerivAt (by simpa using h2)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact h2)).differentiable one_ne_zero) x
  show fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp [hs (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]


lemma ibp {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (j : Fin n) :
    ∫ x, a x * partialDeriv b j x = - ∫ x, partialDeriv a j x * b x := by
  have hac : Continuous a := ha.continuous
  have hbc' : Continuous b := hb.continuous
  have hpa : Continuous (partialDeriv a j) := (pd_contDiff ha j).continuous
  have hpb : Continuous (partialDeriv b j) := (pd_contDiff hb j).continuous
  have h1 := ha.differentiable (by simp)
  have h2 := hb.differentiable (by simp)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := EuclideanSpace.single j 1)
    ((hpa.mul hbc').integrable_of_hasCompactSupport hbc.mul_left)
    ((hac.mul hpb).integrable_of_hasCompactSupport (pd_hasCompactSupport hbc j).mul_left)
    ((hac.mul hbc').integrable_of_hasCompactSupport hbc.mul_left)
    (fun x _ => h1 x) (fun x _ => h2 x)

lemma test_swap {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    ∫ x, partialDeriv a j x * partialDeriv b i x = ∫ x, partialDeriv a i x * partialDeriv b j x := by
  have e1 : ∫ x, partialDeriv a j x * partialDeriv b i x
      = ∫ x, partialDeriv b i x * partialDeriv a j x := by
    congr 1; ext x; ring
  have e2 : ∫ x, partialDeriv a i x * partialDeriv b j x
      = ∫ x, partialDeriv b j x * partialDeriv a i x := by
    congr 1; ext x; ring
  rw [e1, e2, ibp (pd_contDiff hb i) ha hac j, ibp (pd_contDiff hb j) ha hac i]
  congr 2; ext x; rw [pd_swap hb]


lemma memLp_test {a : Space n → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (K : Set (Space n)) :
    MemLp a 2 (volume.restrict K) :=
  (ha.memLp_of_hasCompactSupport hac).restrict K

lemma inner_toLp {K : Set (Space n)} {a b : Space n → ℝ} (ha : MemLp a 2 (volume.restrict K))
    (hb : MemLp b 2 (volume.restrict K)) (hsupp : ∀ x, x ∉ K → a x = 0) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x := by
  rw [MeasureTheory.L2.inner_def]
  have : (fun x => inner ℝ ((ha.toLp a : L2 K) x) ((hb.toLp b : L2 K) x)) =ᵐ[volume.restrict K]
      fun x => a x * b x := by
    filter_upwards [MemLp.coeFn_toLp ha, MemLp.coeFn_toLp hb] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  rw [integral_congr_ae this]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hsupp x hx])

lemma frob_algebra {K : Set (Space n)} (U : Fin n → Fin n → L2 K)
    (h : ∑ i, ∑ j, inner ℝ (U i j) (U j i) = ‖tr U‖ ^ 2) :
    frob U = ‖tr U‖ ^ 2 + antiEnergy (skew U) := by
  have split : ∀ F : Fin n → Fin n → ℝ, ∑ i, ∑ j, F i j =
      (∑ i, ∑ j, if i < j then F i j else 0) + (∑ i, ∑ j, if j < i then F i j else 0)
        + ∑ i, F i i := by
    intro F
    have : ∀ i j, F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0)
        + (if i = j then F i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij, hij.ne, not_lt_of_gt hij]
      · subst hij; simp
      · simp [hij, hij.ne', not_lt_of_gt hij]
    calc ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i < j then F i j else 0) + (if j < i then F i j else 0)
        + (if i = j then F i j else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => this i j
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
  have flip : ∀ F : Fin n → Fin n → ℝ, (∑ i, ∑ j, if i < j then F j i else 0)
      = ∑ i, ∑ j, if j < i then F i j else 0 := by
    intro F; rw [Finset.sum_comm]
  have hA : antiEnergy (skew U) = (∑ i, ∑ j, if i < j then ‖U i j‖ ^ 2 else 0)
      + (∑ i, ∑ j, if j < i then ‖U i j‖ ^ 2 else 0)
      - 2 * ∑ i, ∑ j, if i < j then inner ℝ (U i j) (U j i) else 0 := by
    rw [← flip (fun i j => ‖U i j‖ ^ 2), Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    unfold antiEnergy skew
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [norm_sub_sq_real]; ring
    · ring
  have hI := split (fun i j => inner ℝ (U i j) (U j i))
  have hsym : (∑ i, ∑ j, if j < i then inner ℝ (U i j) (U j i) else 0)
      = ∑ i, ∑ j, if i < j then inner ℝ (U i j) (U j i) else 0 := by
    rw [← flip]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  have hF := split (fun i j => ‖U i j‖ ^ 2)
  simp only [real_inner_self_eq_norm_sq] at hI
  unfold frob
  rw [hF, hA, ← h, hI, hsym]
  ring

lemma trace_identity_test {K : Set (Space n)} (φ : Fin n → Space n → ℝ)
    (hφ : ∀ i, HunterPDE.Shared.IsTestFunction K (φ i)) :
    ∑ i, ∑ j, inner ℝ
        ((memLp_test (pd_contDiff (hφ i).1 j).continuous (pd_hasCompactSupport (hφ i).2.1 j) K).toLp
          (partialDeriv (φ i) j))
        ((memLp_test (pd_contDiff (hφ j).1 i).continuous (pd_hasCompactSupport (hφ j).2.1 i) K).toLp
          (partialDeriv (φ j) i))
      = ‖∑ i, (memLp_test (pd_contDiff (hφ i).1 i).continuous
          (pd_hasCompactSupport (hφ i).2.1 i) K).toLp (partialDeriv (φ i) i)‖ ^ 2 := by
  have hs : ∀ i j x, x ∉ K → partialDeriv (φ i) j x = 0 := fun i j x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hφ i).2.2 (tsupport_pd_subset _ _ h)))
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_toLp _ _ (hs i j), inner_toLp _ _ (hs i i)]
  exact test_swap (hφ i).1 (hφ i).2.1 (hφ j).1 i j

lemma frob_identity {K : Set (Space n)} (U : Fin n → Fin n → L2 K) (hU : TestGradLimit U) :
    frob U = ‖tr U‖ ^ 2 + antiEnergy (skew U) := by
  apply frob_algebra
  obtain ⟨φ, hφ, hlim⟩ := hU
  let J : ℕ → Fin n → Fin n → L2 K := fun k i j =>
    (memLp_test (pd_contDiff (hφ k i).1 j).continuous (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp
      (partialDeriv (φ k i) j)
  have hJ : ∀ i j, Tendsto (fun k => J k i j) atTop (𝓝 (U i j)) := by
    intro i j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : ∀ k, ‖J k i j - U i j‖ = (eLpNorm (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x
        - U i j x) 2 (volume.restrict K)).toReal := by
      intro k
      rw [Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (J k i j) (U i j), MemLp.coeFn_toLp
        (memLp_test (pd_contDiff (hφ k i).1 j).continuous (pd_hasCompactSupport (hφ k i).2.1 j) K)]
        with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    simp_rw [this]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim i j)
    exact h0
  let F : (Fin n → Fin n → L2 K) → ℝ := fun V =>
    ∑ i, ∑ j, inner ℝ (V i j) (V j i) - ‖∑ i, V i i‖ ^ 2
  have hF0 : ∀ k, F (J k) = 0 := by
    intro k
    simp only [F, sub_eq_zero]
    exact trace_identity_test (φ k) (hφ k)
  have hFlim : Tendsto (fun k => F (J k)) atTop (𝓝 (F U)) := by
    simp only [F]
    refine Tendsto.sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hJ i j).inner (hJ j i)) ?_
    exact ((tendsto_finsetSum _ fun i _ => hJ i i).norm).pow 2
  have : F U = 0 := tendsto_nhds_unique hFlim (by simp [hF0])
  simp only [F, sub_eq_zero] at this
  simpa [tr] using this

end KVAux_B3

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} {Ω : Set (Space n)} (hΩ : IsDomain Ω) (u : V Ω) :
    fieldEnergy u = ‖divergence u‖ ^ 2 + antiEnergy (antiGradient u) := by
  have hU : TestGradLimit (fun i j => (u.val i).grad j) := by
    choose φ hφ h1 h2 using fun i => u.property i
    exact ⟨fun k i => φ i k, fun k i => hφ i k, fun i j => h2 i j⟩
  exact KVAux_B3.frob_identity _ hU
