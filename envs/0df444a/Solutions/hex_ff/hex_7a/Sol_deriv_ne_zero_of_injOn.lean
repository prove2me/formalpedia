-- Prove2me | solution 1 for deriv_ne_zero_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:00:17.999763+00:00
-- url     : https://prove2.me/submissions/84d2f37b-7ac7-4bb2-9c8e-5211691244d8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {a : ℂ} (ha : a ∈ U) :
    deriv f a ≠ 0 := by
  intro h0
  have hUa : U ∈ 𝓝 a := hU.mem_nhds ha
  have han : AnalyticAt ℂ f a := (hf.analyticOnNhd hU) a ha
  set g : ℂ → ℂ := fun z => f z - f a with hg
  have hgan : AnalyticAt ℂ g a := han.sub analyticAt_const
  -- `g` is not identically zero near `a`
  have hnz : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := by
    intro hev
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hev hUa)
    have hmem : a + (ε / 2 : ℝ) ∈ ball a ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have h1 := hεsub hmem
    have h2 : f (a + (ε / 2 : ℝ)) = f a := sub_eq_zero.1 h1.1
    have := hinj h1.2 ha h2
    have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination this
    have : ε / 2 = 0 := by exact_mod_cast this
    linarith
  obtain ⟨n, h, hhan, hha, hgeq⟩ := hgan.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  simp only [smul_eq_mul] at hgeq
  -- `n ≥ 2`
  have hga : g a = 0 := by simp [hg]
  have hderg : deriv g a = 0 := by
    have : deriv g a = deriv f a := by
      rw [hg, deriv_sub_const]
    rw [this, h0]
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exfalso
      interval_cases n
      · have := hgeq.self_of_nhds
        simp only [pow_zero, one_mul] at this
        exact hha (this ▸ hga)
      · have hd : HasDerivAt (fun z => (z - a) ^ 1 * h z)
            (1 * h a + (a - a) ^ 1 * deriv h a) a := by
          have h1 : HasDerivAt (fun z => (z - a) ^ 1) 1 a := by
            simpa using (hasDerivAt_id a).sub_const a
          exact h1.mul hhan.differentiableAt.hasDerivAt
        have := hd.deriv
        rw [← Filter.EventuallyEq.deriv_eq hgeq] at this
        rw [hderg] at this
        simp at this
        exact hha this.symm
    · exact hn
  have hn0 : n ≠ 0 := by omega
  -- an `n`-th root of `h` near `a`
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ n = h a := IsAlgClosed.exists_pow_nat_eq _ (by omega)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hha (by rw [← hc, zero_pow hn0])
  set q : ℂ → ℂ := fun z => h z / h a with hq
  have hqa : q a = 1 := div_self hha
  have hqan : AnalyticAt ℂ q a := hhan.div analyticAt_const hha
  have hslit : q a ∈ slitPlane := by rw [hqa]; exact one_mem_slitPlane
  set ψ : ℂ → ℂ := fun z => c * exp (log (q z) / n) with hψ
  have hψan : AnalyticAt ℂ ψ a := by
    apply analyticAt_const.mul
    apply AnalyticAt.cexp
    exact (hqan.clog hslit).div analyticAt_const (by exact_mod_cast hn0)
  have hψpow : ∀ᶠ z in 𝓝 a, ψ z ^ n = h z := by
    have hev : ∀ᶠ z in 𝓝 a, q z ∈ slitPlane :=
      hqan.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hslit)
    filter_upwards [hev] with z hz
    have hqz : q z ≠ 0 := slitPlane_ne_zero hz
    rw [hψ, mul_pow, hc, ← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn0),
      exp_log hqz, hq]
    field_simp
  set φ : ℂ → ℂ := fun z => (z - a) * ψ z with hφ
  have hφan : AnalyticAt ℂ φ a := (analyticAt_id.sub analyticAt_const).mul hψan
  have hφa : φ a = 0 := by simp [hφ]
  have hψa : ψ a = c := by simp [hψ, hqa]
  have hφd : HasDerivAt φ c a := by
    have h := ((hasDerivAt_id a).sub_const a).mul hψan.differentiableAt.hasDerivAt
    refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
      (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h
    · funext z
      rfl
    · simp [hψa]
  have hφnc : ¬ ∀ᶠ z in 𝓝 a, φ z = φ a := by
    intro hev
    have : deriv φ a = 0 := by
      have hev' : φ =ᶠ[𝓝 a] fun _ => φ a := hev
      rw [hev'.deriv_eq]
      simp
    rw [hφd.deriv] at this
    exact hc0 this
  have hopen : 𝓝 (φ a) ≤ map φ (𝓝 a) :=
    hφan.eventually_constant_or_nhds_le_map_nhds.resolve_left hφnc
  -- a neighbourhood of `a` where `g = φⁿ`
  have hVmem : {z | z ∈ U ∧ g z = φ z ^ n} ∈ 𝓝 a := by
    filter_upwards [hUa, hgeq, hψpow] with z hz h1 h2
    refine ⟨hz, ?_⟩
    rw [h1, hφ, mul_pow, h2]
  have himg : φ '' {z | z ∈ U ∧ g z = φ z ^ n} ∈ 𝓝 0 := by
    rw [← hφa]
    exact hopen (image_mem_map hVmem)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 himg
  set ε : ℂ := ((δ / 2 : ℝ) : ℂ) with hε
  set ζ : ℂ := exp (2 * Real.pi * I / n) with hζ
  have hζprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζ1 : ζ ≠ 1 := hζprim.ne_one (by omega)
  have hζn : ζ ^ n = 1 := hζprim.pow_eq_one
  have hζnorm : ‖ζ‖ = 1 := hζprim.norm'_eq_one hn0
  have hεnorm : ‖ε‖ = δ / 2 := by
    rw [hε, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hε0 : ε ≠ 0 := by
    intro h; rw [h, norm_zero] at hεnorm; linarith
  have hm1 : ε ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, hεnorm]; linarith
  have hm2 : ε * ζ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, hεnorm, hζnorm]; linarith
  obtain ⟨z1, ⟨hz1U, hz1g⟩, hz1⟩ := hδsub hm1
  obtain ⟨z2, ⟨hz2U, hz2g⟩, hz2⟩ := hδsub hm2
  have hgz : g z1 = g z2 := by
    rw [hz1g, hz2g, hz1, hz2, mul_pow, hζn, mul_one]
  have hfz : f z1 = f z2 := by
    simpa [hg] using hgz
  have hz12 := hinj hz1U hz2U hfz
  rw [hz12, hz2] at hz1
  have : ε * (ζ - 1) = 0 := by linear_combination hz1
  rcases mul_eq_zero.1 this with h | h
  · exact hε0 h
  · exact hζ1 (sub_eq_zero.1 h)
