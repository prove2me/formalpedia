-- Prove2me | solution 1 for RoughSurfaceScattering.morse_change_of_variables
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T08:00:59.335718+00:00
-- url     : https://prove2.me/submissions/49ed8b77-30b4-4335-b7fc-4b6211794c65

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology



lemma hasDerivAt_param (w F : ℝ → ℝ) (hw : Continuous w) (hF : ContDiff ℝ 1 F) (u : ℝ) :
    HasDerivAt (fun u => ∫ r in (0 : ℝ)..1, w r * F (r * u))
      (∫ r in (0 : ℝ)..1, (w r * r) * deriv F (r * u)) u := by
  have hF' : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hdF : ∀ y, HasDerivAt F (deriv F y) y := fun y =>
    (hF.differentiable (by simp) y).hasDerivAt
  -- a uniform bound for the derivative on `[0,1] × [u-1, u+1]`
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (u - 1) (u + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => (w p.1 * p.1) * deriv F (p.1 * p.2))
    (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun v r => (w r * r) * deriv F (r * v)) (bound := fun _ => B)
    (s := Set.Ioo (u - 1) (u + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun v => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_ intervalIntegrable_const ?_).2
  · refine ae_of_all _ fun r hr v hv => ?_
    rw [Set.uIoc_of_le zero_le_one] at hr
    exact hB (r, v) ⟨⟨hr.1.le, hr.2⟩, ⟨hv.1.le, hv.2.le⟩⟩
  · refine ae_of_all _ fun r _ v _ => ?_
    have := ((hdF (r * v)).comp v ((hasDerivAt_id v).const_mul r)).const_mul (w r)
    refine this.congr_deriv ?_
    simp only [id, mul_one]; ring

lemma contDiff_param_nat (n : ℕ) : ∀ (w F : ℝ → ℝ), Continuous w → ContDiff ℝ (⊤ : ℕ∞) F →
    ContDiff ℝ n (fun u => ∫ r in (0 : ℝ)..1, w r * F (r * u)) := by
  induction n with
  | zero =>
    intro w F hw hF
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by have := hF.continuous; fun_prop) _ _
  | succ n ih =>
    intro w F hw hF
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_param w F hw hF1 u).differentiableAt, by simp, ?_⟩
    have e : deriv (fun u => ∫ r in (0 : ℝ)..1, w r * F (r * u)) =
        fun u => ∫ r in (0 : ℝ)..1, (w r * r) * deriv F (r * u) :=
      funext fun u => (hasDerivAt_param w F hw hF1 u).deriv
    rw [e]
    have hdF : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := by simpa using ContDiff.iterate_deriv 1 hF
    exact ih (fun r => w r * r) (deriv F) (by fun_prop) hdF

lemma contDiff_param (w F : ℝ → ℝ) (hw : Continuous w) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => ∫ r in (0 : ℝ)..1, w r * F (r * u)) := by
  rw [contDiff_infty]
  exact fun n => contDiff_param_nat n w F hw hF

/-- Hadamard: `F u - F 0 = u * ∫₀¹ F'(r u) dr` -/
lemma hadamard (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (u : ℝ) :
    F u - F 0 = u * ∫ r in (0 : ℝ)..1, 1 * deriv F (r * u) := by
  have hdF : ∀ y, HasDerivAt F (deriv F y) y := fun y => (hF.differentiable (by simp) y).hasDerivAt
  have hc : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have h1 : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r => F (r * u)) (deriv F (r * u) * u) r :=
    fun r _ => (hdF (r * u)).comp r ((hasDerivAt_id r).mul_const u) |>.congr_deriv (by simp)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [one_mul, zero_mul] at this
  rw [← this, intervalIntegral.integral_mul_const]
  simp only [one_mul]
  ring


/-- Step 1: `φ(c+u) - φ(c) = -u² q(u)` with `q` smooth and `q 0 = -φ''(c)/2`. -/
lemma morse_q (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (c : ℝ) (hc : deriv φ c = 0) :
    ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧ q 0 = -(deriv (deriv φ) c) / 2 ∧
      ∀ u, φ (c + u) - φ c = -(u ^ 2 * q u) := by
  set F1 : ℝ → ℝ := fun u => φ (c + u)
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) F1 := hφ.comp (contDiff_const.add contDiff_id)
  have hdF1 : ∀ v, deriv F1 v = deriv φ (c + v) := fun v => by
    simp only [F1]; rw [deriv_comp_const_add]
  set F2 : ℝ → ℝ := deriv F1
  have hF2 : ContDiff ℝ (⊤ : ℕ∞) F2 := by simpa using ContDiff.iterate_deriv 1 hF1
  have hF20 : F2 0 = 0 := by simp only [F2, hdF1, add_zero, hc]
  have hdF2 : ∀ v, deriv F2 v = deriv (deriv φ) (c + v) := fun v => by
    have e : F2 = fun v => deriv φ (c + v) := funext hdF1
    rw [e, deriv_comp_const_add]
  set ψ : ℝ → ℝ := fun v => ∫ r in (0 : ℝ)..1, 1 * deriv F2 (r * v)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_param (fun _ => 1) (deriv F2) continuous_const (by simpa using ContDiff.iterate_deriv 1 hF2)
  have hF2ψ : ∀ v, F2 v = v * ψ v := fun v => by
    have := hadamard F2 (hF2.of_le (by exact_mod_cast le_top)) v
    rw [hF20, sub_zero] at this; exact this
  set B : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..1, r * ψ (r * u)
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_param (fun r => r) ψ continuous_id hψ
  refine ⟨fun u => -B u, hB.neg, ?_, fun u => ?_⟩
  · simp only [B, ψ, mul_zero, hdF2, add_zero, one_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_mul_const]
    simp; ring
  · have h1 := hadamard F1 (hF1.of_le (by exact_mod_cast le_top)) u
    simp only [F1, add_zero] at h1
    rw [h1]
    simp only [one_mul]
    have : ∫ r in (0 : ℝ)..1, deriv F1 (r * u) = u * B u := by
      simp only [B]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show F2 (r * u) = _
      rw [hF2ψ]; ring
    rw [this]; ring

/-- Step 2: the Morse coordinate `s(u) = u √(q(u)/μ)`. -/
lemma morse_s (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (μ : ℝ) (hμ : 0 < μ) (hq0 : q 0 = μ) :
    let s : ℝ → ℝ := fun u => u * Real.sqrt (q u / μ)
    (∀ u, 0 < q u → ContDiffAt ℝ (⊤ : ℕ∞) s u) ∧ s 0 = 0 ∧ HasDerivAt s 1 0 ∧
      ∀ u, 0 ≤ q u → μ * s u ^ 2 = u ^ 2 * q u := by
  intro s
  have hsq : ∀ u, 0 < q u → ContDiffAt ℝ (⊤ : ℕ∞) (fun u => Real.sqrt (q u / μ)) u := fun u hu =>
    (Real.contDiffAt_sqrt (div_pos hu hμ).ne').comp u (hq.contDiffAt.div_const μ)
  refine ⟨fun u hu => contDiffAt_id.mul (hsq u hu), by simp [s], ?_, fun u hu => ?_⟩
  · have hd := (hsq 0 (hq0 ▸ hμ)).differentiableAt (by simp)
    have := (hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt
    simp only [id, one_mul, zero_mul, add_zero, hq0, div_self hμ.ne', Real.sqrt_one] at this
    exact this
  · simp only [s]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hu hμ.le)]
    field_simp

theorem solution (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (hc : deriv φ c = 0) (h2 : deriv (deriv φ) c < 0) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      ∃ σ1 σ2 η : ℝ, 0 < σ1 ∧ 0 < σ2 ∧ 0 < η ∧ ∃ G : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (-σ1 - η) (σ2 + η)) ∧ G 0 = g c ∧
        ∀ x : ℝ, (∫ t in (c - δ)..(c + δ), Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) =
          Complex.exp (Complex.I * (x * φ c)) *
            ∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * ((|deriv (deriv φ) c| / 2 : ℝ) * x)) *
              (s : ℂ) ^ 2) * (G s : ℂ) := by
  classical
  obtain ⟨q, hq, hq0, hqφ⟩ := morse_q φ hφ c hc
  set μ : ℝ := |deriv (deriv φ) c| / 2 with hμdef
  have hμ0 : μ = -(deriv (deriv φ) c) / 2 := by rw [hμdef, abs_of_neg h2]
  have hμ : 0 < μ := by rw [hμ0]; linarith
  have hq0' : q 0 = μ := by rw [hq0, hμ0]
  obtain ⟨hsC, hs0, hs'0, hsq⟩ := morse_s q hq μ hμ hq0'
  set s : ℝ → ℝ := fun u => u * Real.sqrt (q u / μ) with hsdef
  have hQo : IsOpen {u : ℝ | 0 < q u} := isOpen_lt continuous_const hq.continuous
  -- the local inverse
  have h0Q : (0 : ℝ) ∈ {u : ℝ | 0 < q u} := by simp [hq0', hμ]
  set e := (hsC 0 h0Q).toOpenPartialHomeomorph s (hs'0.hasFDerivAt_equiv one_ne_zero) (by simp)
  have he : (e : ℝ → ℝ) = s := rfl
  have h0src : (0 : ℝ) ∈ e.source :=
    (hsC 0 h0Q).mem_toOpenPartialHomeomorph_source _ (by simp)
  -- the derivative of `s` is positive near `0`
  have hdsc : ContinuousOn (deriv s) {u : ℝ | 0 < q u} := by
    have : ContDiffOn ℝ (⊤ : ℕ∞) s {u : ℝ | 0 < q u} := fun u hu => (hsC u hu).contDiffWithinAt
    exact this.continuousOn_deriv_of_isOpen hQo (by simp)
  set P : Set ℝ := {u : ℝ | 0 < q u} ∩ deriv s ⁻¹' Set.Ioi 0
  have hPo : IsOpen P := hdsc.isOpen_inter_preimage hQo isOpen_Ioi
  have h0P : (0 : ℝ) ∈ P := ⟨h0Q, by simp [hs'0.deriv]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.open_source.inter hPo) 0 ⟨h0src, h0P⟩
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hIcc : Set.Icc (-ρ) ρ ⊆ e.source ∩ P := fun u hu => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2, hρdef])
  refine ⟨ρ / 2, by positivity, fun δ hδ hδle => ?_⟩
  have hδρ : δ < ρ := by linarith
  have hcont : ContinuousOn s (Set.Icc (-ρ) ρ) := fun u hu =>
    (hsC u (hIcc hu).2.1).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn s (Set.Icc (-ρ) ρ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (fun u hu => by
      rw [interior_Icc] at hu; exact (hIcc ⟨hu.1.le, hu.2.le⟩).2.2)
  have mρ1 : -ρ ∈ Set.Icc (-ρ) ρ := ⟨le_rfl, by linarith⟩
  have mρ2 : ρ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, le_rfl⟩
  have mδ1 : -δ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
  have mδ2 : δ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
  have m0 : (0 : ℝ) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
  have hsm1 : s (-δ) < 0 := hs0 ▸ hmono mδ1 m0 (by linarith)
  have hsp1 : 0 < s δ := hs0 ▸ hmono m0 mδ2 hδ
  have hlo : s (-ρ) < s (-δ) := hmono mρ1 mδ1 (by linarith)
  have hhi : s δ < s ρ := hmono mδ2 mρ2 hδρ
  set η := min (s (-δ) - s (-ρ)) (s ρ - s δ) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  set J : Set ℝ := Set.Ioo (-(-s (-δ)) - η) (s δ + η) with hJdef
  have hJ : J ⊆ Set.Ioo (s (-ρ)) (s ρ) := fun y hy => by
    have a1 := min_le_left (s (-δ) - s (-ρ)) (s ρ - s δ)
    have a2 := min_le_right (s (-δ) - s (-ρ)) (s ρ - s δ)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hivt : Set.Ioo (s (-ρ)) (s ρ) ⊆ s '' Set.Ioo (-ρ) ρ :=
    intermediate_value_Ioo (by linarith) hcont
  have hpre : ∀ y ∈ J, ∃ u ∈ Set.Icc (-ρ) ρ, s u = y := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hivt (hJ hy); exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
  have hinv : ∀ u ∈ Set.Icc (-ρ) ρ, s u ∈ e.target ∧ e.symm (s u) = u := fun u hu =>
    ⟨e.map_source (hIcc hu).1, e.left_inv (hIcc hu).1⟩
  have hds : ∀ u ∈ Set.Icc (-ρ) ρ, HasDerivAt s (deriv s u) u := fun u hu =>
    ((hsC u (hIcc hu).2.1).differentiableAt (by simp)).hasDerivAt
  have hdsym : ∀ u ∈ Set.Icc (-ρ) ρ, HasDerivAt e.symm (deriv s u)⁻¹ (s u) := fun u hu => by
    obtain ⟨ht, hl⟩ := hinv u hu
    refine e.hasDerivAt_symm ht (hIcc hu).2.2.ne' ?_
    rw [hl]; exact hds u hu
  have hsymC : ContDiffOn ℝ (⊤ : ℕ∞) e.symm J := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hpre y hy
    obtain ⟨ht, hl⟩ := hinv u hu
    refine (e.contDiffAt_symm_deriv (hIcc hu).2.2.ne' ht ?_ ?_).contDiffWithinAt
    · rw [hl]; exact hds u hu
    · rw [hl]; exact hsC u (hIcc hu).2.1
  have hdsymC : ContDiffOn ℝ (⊤ : ℕ∞) (deriv e.symm) J := hsymC.deriv_of_isOpen isOpen_Ioo (by simp)
  set G : ℝ → ℝ := fun σ => g (c + e.symm σ) * deriv e.symm σ with hGdef
  have hGC : ContDiffOn ℝ (⊤ : ℕ∞) G J :=
    (hg.comp_contDiffOn (contDiffOn_const.add hsymC)).mul hdsymC
  have hG0 : G 0 = g c := by
    obtain ⟨_, hl⟩ := hinv 0 m0
    have hd := (hdsym 0 m0).deriv
    rw [hs0] at hl hd
    simp only [G, hl, add_zero, hd, hs'0.deriv, inv_one, mul_one]
  refine ⟨-s (-δ), s δ, η, by linarith, hsp1, hη, G, hGC, hG0, fun x => ?_⟩
  set K : ℝ → ℂ := fun σ => Complex.exp (-(Complex.I * ((μ : ℝ) * x)) * (σ : ℂ) ^ 2) * (G σ : ℂ)
  have hKc : ContinuousOn K J :=
    ((by fun_prop : Continuous fun σ : ℝ =>
      Complex.exp (-(Complex.I * ((μ : ℝ) * x)) * (σ : ℂ) ^ 2)).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hGC.continuousOn)
  have hδI : Set.uIcc (-δ) δ ⊆ Set.Icc (-ρ) ρ := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have himg : s '' Set.uIcc (-δ) δ ⊆ J := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le (by linarith)] at hu
    have a1 : s (-δ) ≤ s u := hmono.le_iff_le mδ1 (hδI (by rw [Set.uIcc_of_le (by linarith)]; exact hu)) |>.mpr hu.1
    have a2 : s u ≤ s δ := hmono.le_iff_le (hδI (by rw [Set.uIcc_of_le (by linarith)]; exact hu)) mδ2 |>.mpr hu.2
    exact ⟨by linarith, by linarith⟩
  have hcov := intervalIntegral.integral_deriv_smul_comp' (a := -δ) (b := δ) (f := s) (f' := deriv s)
    (g := K) (fun u hu => hds u (hδI hu))
    (hdsc.mono fun u hu => (hIcc (hδI hu)).2.1) (hKc.mono himg)
  rw [neg_neg]
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  rw [show c - δ = c + -δ by ring, ← intervalIntegral.integral_comp_add_left]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have huI := hδI hu
  obtain ⟨_, hl⟩ := hinv u huI
  have hq_pos : 0 < q u := (hIcc huI).2.1
  have hdpos : deriv s u ≠ 0 := (hIcc huI).2.2.ne'
  have hφu : φ (c + u) = φ c - μ * s u ^ 2 := by
    rw [hsq u hq_pos.le]; linarith [hqφ u]
  have hGsu : G (s u) = g (c + u) * (deriv s u)⁻¹ := by
    simp only [G, hl, (hdsym u huI).deriv]
  simp only [Function.comp, K, hGsu, hφu, Complex.real_smul]
  have hdc : ((deriv s u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdpos
  push_cast
  rw [show Complex.I * ((x : ℂ) * ((φ c : ℂ) - (μ : ℂ) * (s u : ℂ) ^ 2)) =
    Complex.I * (x * φ c) + -(Complex.I * ((μ : ℂ) * x)) * (s u : ℂ) ^ 2 by ring, Complex.exp_add]
  field_simp
