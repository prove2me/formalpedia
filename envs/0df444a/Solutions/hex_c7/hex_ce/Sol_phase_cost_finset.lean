-- Prove2me | solution 1 for phase_cost_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:41.045109+00:00
-- url     : https://prove2.me/submissions/28fb448b-e94a-44bf-8b1a-e1966599f54e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_77.hex_e7.Thm_finiteDimensional_ker_of_isCompactOperator
public import Theorems.hex_34.hex_f2.Thm_phase_cost_finiteDim
public import Theorems.hex_cb.hex_f7.Thm_exists_local_window
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt
public import Theorems.hex_86.hex_38.Thm_IsAdmissiblePath_continuousOn_generator
public import Theorems.hex_2b.hex_78.Thm_IsAdmissiblePath_isCompactOperator
public import Theorems.hex_7d.hex_c5.Thm_exists_finite_approx_path_gen
public import Theorems.hex_07.hex_b0.Thm_norm_isometry_apply
public import Theorems.hex_8b.hex_1d.Thm_inner_compress_gen
public import Theorems.hex_60.hex_79.Thm_compress_gen_isSelfAdjoint
public import Theorems.hex_34.hex_09.Thm_crossings_near_of_approx
public import Theorems.hex_96.hex_be.Thm_kyFan_compress_gen_le
public import Theorems.hex_a1.hex_4b.Thm_crossingMult_eq_finrank
public import Theorems.hex_01.hex_2f.Thm_exists_sep_radius
public import Theorems.hex_5f.hex_15.Thm_finiteDimensional_finset_sup_of

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.pi) (s : Finset ℝ) (hs : ↑s ⊆ Ioo 0 b)
    (m : ℕ) (hm : (m : ℕ∞) ≤ ∑ t ∈ s, crossingMult U α t) :
    ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (generator U b t) := by
  classical
  set L := generator U b with hLdef
  have hb0 : 0 ≤ b := hU.pos.le
  have heα : exp (α * I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, add_zero, mul_one, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    replace him : α = n * (2 * Real.pi) := by
      rw [him]; congr 1; simp
    have h1 : (0 : ℝ) < n := by
      by_contra hc; push_neg at hc; nlinarith [Real.pi_pos]
    have h2 : (n : ℝ) < 1 := by
      by_contra hc; push_neg at hc; nlinarith [Real.pi_pos]
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  set K₀ : ℝ → Submodule ℂ E :=
    fun t => LinearMap.ker ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
    with hK₀def
  have hK₀fin : ∀ t ∈ Icc 0 b, FiniteDimensional ℂ (K₀ t) := fun t ht =>
    finiteDimensional_ker_of_isCompactOperator (hU.isCompactOperator ht) heα
  have hmult : ∀ t ∈ Icc 0 b, crossingMult U α t = (finrank ℂ (K₀ t) : ℕ∞) := fun t ht => by
    haveI := hK₀fin t ht
    exact crossingMult_eq_finrank
  obtain ⟨h₀, hh₀, hwin₀, hsep⟩ := exists_sep_radius hs
  -- local windows around the crossing times
  have hloc : ∀ t ∈ s, ∃ δ > 0, δ ≤ 1 ∧ ∃ r > 0, r ≤ h₀ ∧ ∃ c > 0,
      (∀ u ∈ Icc (t - r) (t + r), ∀ x, c * ‖x‖ ≤ ‖(U u - exp ((α + δ : ℝ) * I) • 1) x‖) ∧
      (∀ θ ∈ Icc α (α + δ), ∀ x, c * ‖x‖ ≤ ‖(U (t - r) - exp ((θ : ℂ) * I) • 1) x‖) ∧
      (∀ θ ∈ Icc (α - δ) α, ∀ x, c * ‖x‖ ≤ ‖(U (t + r) - exp ((θ : ℂ) * I) • 1) x‖) := by
    intro t ht
    have htI : t ∈ Ioo 0 b := hs ht
    have htIcc := Ioo_subset_Icc_self htI
    haveI := hK₀fin t htIcc
    have hd : HasDerivAt U (I • (U t * L t)) t :=
      (hU.hasDerivWithinAt t htIcc).hasDerivAt (Icc_mem_nhds htI.1 htI.2)
    exact exists_local_window hd (hU.unitary t htIcc) (hU.isCompactOperator htIcc) heα
      (hU.strictPos t ⟨htI.1, htI.2.le⟩) (K₀ t) (fun v => by simp [K₀]) hh₀
  choose! δ hδ hδ1 r hr0 hrh₀ c hc hA hB hB' using hloc
  -- the approximation error
  have hε : ∀ t ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c t ∧ ε ^ 2 < 2 - 2 * Real.cos (δ t) := by
    intro t ht
    have hcos : 0 < 2 - 2 * Real.cos (δ t) := by
      have : Real.cos (δ t) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by linarith [hδ1 t ht, Real.pi_gt_three]) (hδ t ht)
      linarith
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < c t := eventually_lt_nhds (hc t ht)
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ^ 2 < 2 - 2 * Real.cos (δ t) := by
      have : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact this.eventually (eventually_lt_nhds hcos)
    exact nhdsWithin_le_nhds (h1.and h2)
  obtain ⟨ε, hεs, hεpos⟩ :=
    (((Filter.eventually_all_finset s).2 hε).and eventually_mem_nhdsWithin).exists
  -- the finite-dimensional approximation
  set X₀ : Submodule ℂ E := s.sup K₀ with hX₀
  haveI : FiniteDimensional ℂ X₀ := finiteDimensional_finset_sup_of s K₀
    (fun t ht => hK₀fin t (Ioo_subset_Icc_self (hs ht)))
  obtain ⟨F, _, _, _, ι, π, V, hadj, hπι, hX, hV0, hVu, hVd, hcl⟩ :=
    exists_finite_approx_path_gen hb0 hU.start hU.unitary hU.hasDerivWithinAt
      hU.continuousOn_generator hU.posTraceClass X₀ (show (0 : ℝ) < ε from hεpos)
  -- crossings of `V` near each crossing of `U`
  have hnear : ∀ t ∈ s, ∃ st : Finset ℝ, ↑st ⊆ Ioo (t - r t) (t + r t) ∧
      (finrank ℂ (K₀ t) : ℕ∞) ≤ ∑ u ∈ st, crossingMult V α u := by
    intro t ht
    haveI := hK₀fin t (Ioo_subset_Icc_self (hs ht))
    have hwin : Icc (t - r t) (t + r t) ⊆ Icc 0 b :=
      (Icc_subset_Icc (by linarith [hrh₀ t ht]) (by linarith [hrh₀ t ht])).trans (hwin₀ t ht)
    exact crossings_near_of_approx hadj hπι hVu hVd hU.posTraceClass hcl hwin (hr0 t ht)
      (hδ t ht) (hεs t ht).1 (hεs t ht).2 (hA t ht) (hB t ht) (hB' t ht) (K₀ t)
      (fun v hv => hX v (Finset.le_sup (f := K₀) ht hv))
      (fun v hv => by simpa [K₀] using hv)
  choose! st hst hstc using hnear
  have hdisj : (s : Set ℝ).PairwiseDisjoint st := by
    intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    have h1 := hst t ht hu
    have h2 := hst t' ht' hu'
    have h3 := hsep t ht t' ht' hne
    have h4 := hrh₀ t ht
    have h5 := hrh₀ t' ht'
    have h6 : |t - u| < r t := abs_sub_lt_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h7 : |u - t'| < r t' := abs_sub_lt_iff.2 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h8 := abs_sub_le t u t'
    linarith
  have hSsub : ↑(s.biUnion st) ⊆ Ioo 0 b := by
    intro u hu
    rw [Finset.coe_biUnion] at hu
    simp only [Set.mem_iUnion, Finset.mem_coe] at hu
    obtain ⟨t, ht, hut⟩ := hu
    have h1 := hst t ht hut
    have h2 := hwin₀ t ht ⟨le_rfl, by linarith [hh₀]⟩
    have h3 := hwin₀ t ht ⟨by linarith [hh₀], le_rfl⟩
    have h4 := hrh₀ t ht
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h3.2]⟩
  have hcount : (m : ℕ∞) ≤ crossingCount V α (Ioo 0 b) := by
    calc (m : ℕ∞) ≤ ∑ t ∈ s, crossingMult U α t := hm
      _ = ∑ t ∈ s, (finrank ℂ (K₀ t) : ℕ∞) :=
          Finset.sum_congr rfl fun t ht => hmult t (Ioo_subset_Icc_self (hs ht))
      _ ≤ ∑ t ∈ s, ∑ u ∈ st t, crossingMult V α u := Finset.sum_le_sum hstc
      _ = ∑ u ∈ s.biUnion st, crossingMult V α u := (Finset.sum_biUnion hdisj).symm
      _ ≤ crossingCount V α (Ioo 0 b) := le_iSup₂_of_le (s.biUnion st) hSsub le_rfl
  -- the finite-dimensional estimate
  have hVc : ContinuousOn V (Icc 0 b) := fun t ht => (hVd t ht).continuousWithinAt
  have hVd' : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * (π ∘L L t ∘L ι))) (Ici t) t :=
    fun t ht => (hVd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (π ∘L L t ∘L ι) := fun t ht =>
    compress_gen_isSelfAdjoint hadj (hU.posTraceClass t (Ico_subset_Icc_self ht)).1.isSelfAdjoint
  have hΦ : Continuous fun A : E →L[ℂ] E => π ∘L A ∘L ι := by fun_prop
  have hAc : ContinuousOn (fun t => π ∘L L t ∘L ι) (Icc 0 b) :=
    hΦ.comp_continuousOn hU.continuousOn_generator
  have hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, (π ∘L L t ∘L ι) x⟫_ℂ := fun t ht x => by
    rw [inner_compress_gen hadj]
    exact (hU.posTraceClass t ht).1.re_inner_nonneg_right _
  have hAsp : ∀ t ∈ Ioo 0 b, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, (π ∘L L t ∘L ι) x⟫_ℂ :=
    fun t ht x hx => by
      rw [inner_compress_gen hadj]
      refine hU.strictPos t ⟨ht.1, ht.2.le⟩ (ι x) fun h => hx ?_
      have := norm_isometry_apply hadj hπι x
      rw [h, norm_zero] at this
      exact norm_eq_zero.1 this.symm
  have hfd := (phase_cost_finiteDim hb0 hVu hV0 hVc hVd' hAs hAc hApos hAsp hα0 hα).2 m hcount
  exact hfd.trans (lintegral_mono fun t => kyFan_compress_gen_le hadj hπι m _)
