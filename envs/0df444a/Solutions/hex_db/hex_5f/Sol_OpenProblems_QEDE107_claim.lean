-- Prove2me | solution 1 for OpenProblems.QEDE107.claim
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-01T04:31:20.663891+00:00
-- url     : https://prove2.me/submissions/7a616ccc-be55-459b-ab3b-33cd373dcf0b

import Mathlib
import Definitions.hex_c0.hex_e3.Def_QED_E107

namespace QEDE107Proof

open MeasureTheory Filter Topology Set OpenProblems.QEDE107

noncomputable section

/-! ## Calculus preliminaries -/

/-- Partial derivative of `f` in direction `v`. -/
def pd (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ × ℝ → ℝ := fun z => fderiv ℝ f z v

lemma contDiff_pd {f : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n)
    (v : ℝ × ℝ) : ContDiff ℝ m (pd f v) :=
  (hf.fderiv_right h).clm_apply contDiff_const

lemma pd_pd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (v w z : ℝ × ℝ) :
    pd (pd f v) w z = fderiv ℝ (fderiv ℝ f) z w v := by
  unfold pd
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

lemma pd_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (v w : ℝ × ℝ) :
    pd (pd f v) w = pd (pd f w) v := by
  funext z
  rw [pd_pd hf, pd_pd hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) w v

lemma clm_decomp (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) : L w = w.1 * L ex + w.2 * L ey := by
  have : w = w.1 • ex + w.2 • ey := by ext <;> simp [ex, ey]
  conv_lhs => rw [this]
  simp [smul_eq_mul]

lemma hasDerivAt_slice1 {f : ℝ × ℝ → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t => f (t, y)) (pd f ex (x, y)) x := by
  have h := hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  simpa [pd, ex, Function.comp_def] using h

lemma hasDerivAt_slice2 {f : ℝ × ℝ → ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t => f (x, t)) (pd f ey (x, y)) y := by
  have h := hf.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  simpa [pd, ey, Function.comp_def] using h

lemma hfd {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hn : n ≠ 0) (z : ℝ × ℝ) :
    HasFDerivAt f (fderiv ℝ f z) z :=
  (hf.differentiable hn z).hasFDerivAt

lemma vanish_cs {η f : ℝ × ℝ → ℝ} (hc : HasCompactSupport η)
    (h : ∀ z, z ∉ tsupport η → f z = 0) : HasCompactSupport f :=
  hc.mono' (fun z hz => by
    by_contra h'
    exact hz (h z h'))

lemma pd_off {η : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∉ tsupport η) (v : ℝ × ℝ) : pd η v z = 0 := by
  have : fderiv ℝ η z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  simp [pd, this]

lemma eq_off {η : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∉ tsupport η) : η z = 0 :=
  image_eq_zero_of_notMem_tsupport hz

/-! ## Hessian entries and hypotheses -/

def aa (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := pd (pd u ex) ex
def bb (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := pd (pd u ey) ex
def cc (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := pd (pd u ey) ey

/-- The quadratic form `∇v · N ∇w` with `N = [[c, b], [b, a]] / (a c)`. -/
def qf (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (v1 v2 w1 w2 : ℝ) : ℝ :=
  (cc u z * v1 * w1 + bb u z * (v1 * w2 + v2 * w1) + aa u z * v2 * w2) / (aa u z * cc u z)

/-- The partial Legendre map `Φ(x, y) = (u_x, y)`. -/
def Φ (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (pd u ex z, z.2)

def Φ' (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (fderiv ℝ (pd u ex) z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma cslice' {f : ℝ × ℝ → ℝ} (hf : Continuous f) (y : ℝ) : Continuous (fun t => f (t, y)) :=
  hf.comp (continuous_id.prodMk continuous_const)

lemma cslice {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x : ℝ) : Continuous (fun t => f (x, t)) :=
  hf.comp (continuous_const.prodMk continuous_id)

/-! ## The logarithmic cutoff -/

def θ (s : ℝ) : ℝ := 1 - Real.smoothTransition s

/-- Logarithmic cutoff: `1` for `log(1+|w|²) ≤ L`, `0` for `log(1+|w|²) ≥ 2L`. -/
def ψ (L : ℝ) (w : ℝ × ℝ) : ℝ := θ (Real.log (1 + w.1 ^ 2 + w.2 ^ 2) / L - 1)

private def radiusTerm (w : ℝ × ℝ) : ℝ := 1 + w.1 ^ 2 + w.2 ^ 2

private def cutoffArg (L : ℝ) (w : ℝ × ℝ) : ℝ :=
  Real.log (radiusTerm w) / L - 1

private theorem radiusTerm_pos (w : ℝ × ℝ) : 0 < radiusTerm w := by
  unfold radiusTerm
  positivity

private theorem radiusTerm_contDiff : ContDiff ℝ 1 radiusTerm := by
  unfold radiusTerm
  fun_prop

private theorem θ_contDiff : ContDiff ℝ 1 θ :=
  contDiff_const.sub Real.smoothTransition.contDiff

private theorem θ_of_nonpos {s : ℝ} (hs : s ≤ 0) : θ s = 1 := by
  simp [θ, Real.smoothTransition.zero_of_nonpos hs]

private theorem θ_of_one_le {s : ℝ} (hs : 1 ≤ s) : θ s = 0 := by
  simp [θ, Real.smoothTransition.one_of_one_le hs]

theorem ψ_contDiff (L : ℝ) : ContDiff ℝ 1 (ψ L) := by
  have hlog := radiusTerm_contDiff.log (fun w => (radiusTerm_pos w).ne')
  have harg : ContDiff ℝ 1 (cutoffArg L) := by
    unfold cutoffArg
    exact (hlog.div_const L).sub contDiff_const
  exact θ_contDiff.comp harg

theorem ψ_eq_one {L : ℝ} (hL : 0 < L) (w : ℝ × ℝ)
    (h : Real.log (1 + w.1 ^ 2 + w.2 ^ 2) ≤ L) : ψ L w = 1 := by
  apply θ_of_nonpos
  apply sub_nonpos.mpr
  exact (div_le_iff₀ hL).mpr (by simpa [radiusTerm] using h)

theorem ψ_eq_zero {L : ℝ} (hL : 0 < L) (w : ℝ × ℝ)
    (h : 2 * L ≤ Real.log (1 + w.1 ^ 2 + w.2 ^ 2)) : ψ L w = 0 := by
  apply θ_of_one_le
  change 1 ≤ Real.log (radiusTerm w) / L - 1
  have hdiv : 2 ≤ Real.log (radiusTerm w) / L := (le_div_iff₀ hL).mpr h
  linarith

private def disc (B : ℝ) : Set (ℝ × ℝ) := {w | radiusTerm w ≤ B}

private theorem disc_closed (B : ℝ) : IsClosed (disc B) :=
  isClosed_le radiusTerm_contDiff.continuous continuous_const

private theorem disc_compact (B : ℝ) : IsCompact (disc B) := by
  apply (isCompact_closedBall (0 : ℝ × ℝ) (B + 1)).of_isClosed_subset
    (disc_closed B)
  intro w hw
  change 1 + w.1 ^ 2 + w.2 ^ 2 ≤ B at hw
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · nlinarith [sq_abs w.1, sq_nonneg w.2, sq_nonneg (|w.1| - 1)]
  · nlinarith [sq_abs w.2, sq_nonneg w.1, sq_nonneg (|w.2| - 1)]

private theorem ψ_compactSupport {L : ℝ} (hL : 0 < L) : HasCompactSupport (ψ L) := by
  apply (disc_compact (Real.exp (2 * L))).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (disc_closed _)
  intro w hw
  change radiusTerm w ≤ Real.exp (2 * L)
  apply (Real.log_le_iff_le_exp (radiusTerm_pos w)).mp
  by_contra! h
  exact hw (ψ_eq_zero hL w h.le)

theorem grad_integrable {L : ℝ} (hL : 0 < L) :
    Integrable (fun w => pd (ψ L) ex w ^ 2 + pd (ψ L) ey w ^ 2) := by
  have hc := (ψ_contDiff L).continuous_fderiv (by norm_num)
  have hcont (v : ℝ × ℝ) : Continuous (pd (ψ L) v) :=
    hc.clm_apply continuous_const
  apply ((hcont ex).pow 2 |>.add ((hcont ey).pow 2)).integrable_of_hasCompactSupport
  apply (ψ_compactSupport hL).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro w hw
  by_contra h
  have hd := fderiv_of_notMem_tsupport ℝ h
  exact hw (by simp [pd, hd])

private theorem θ_deriv_of_lt_zero {s : ℝ} (hs : s < 0) : deriv θ s = 0 := by
  have he : θ =ᶠ[𝓝 s] (fun _ : ℝ => 1) := by
    filter_upwards [eventually_lt_nhds hs] with x hx using θ_of_nonpos hx.le
  simpa using he.deriv_eq

private theorem θ_deriv_of_one_lt {s : ℝ} (hs : 1 < s) : deriv θ s = 0 := by
  have he : θ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
    filter_upwards [eventually_gt_nhds hs] with x hx using θ_of_one_le hx.le
  simpa using he.deriv_eq

private theorem θ_deriv_bounded : ∃ K : ℝ, ∀ s, |deriv θ s| ≤ K := by
  have hs : HasCompactSupport (deriv θ) := by
    apply (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro s hs
    exact ⟨le_of_not_gt (fun h => hs (θ_deriv_of_lt_zero h)),
      le_of_not_gt (fun h => hs (θ_deriv_of_one_lt h))⟩
  simpa only [Real.norm_eq_abs] using
    (θ_contDiff.continuous_deriv (by norm_num)).bounded_above_of_compact_support hs

private theorem pd_ψ (L : ℝ) (w v : ℝ × ℝ) :
    pd (ψ L) v w = deriv θ (cutoffArg L w) *
      ((2 * w.1 * v.1 + 2 * w.2 * v.2) / (radiusTerm w * L)) := by
  have hq := (((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).pow 2).const_add 1).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).pow 2)
  have hlog := hq.log (radiusTerm_pos w).ne'
  have harg := (hlog.mul_const L⁻¹).sub_const 1
  have hθ := (θ_contDiff.differentiable (by norm_num) (cutoffArg L w)).hasDerivAt
  have h := hθ.comp_hasFDerivAt w harg
  change (fderiv ℝ (θ ∘ cutoffArg L) w) v = _
  rw [h.fderiv]
  simp [radiusTerm, smul_eq_mul, div_eq_mul_inv]
  ring

private def radialWeight (B : ℝ) : ℝ × ℝ → ℝ :=
  (disc B).indicator (fun w => (radiusTerm w)⁻¹)

private theorem radialWeight_integrable (B : ℝ) : Integrable (radialWeight B) := by
  have hc := radiusTerm_contDiff.continuous.inv₀ (fun w => (radiusTerm_pos w).ne')
  exact (hc.continuousOn.integrableOn_compact (disc_compact B)).integrable_indicator
    (disc_closed B).measurableSet

private theorem grad_le_radialWeight {L K : ℝ} (hL : 0 < L)
    (hK : ∀ s, |deriv θ s| ≤ K) (w : ℝ × ℝ) :
    pd (ψ L) ex w ^ 2 + pd (ψ L) ey w ^ 2 ≤
      (4 * K ^ 2 / L ^ 2) * radialWeight (Real.exp (2 * L)) w := by
  let q := radiusTerm w
  let t := w.1 ^ 2 + w.2 ^ 2
  let d := deriv θ (cutoffArg L w)
  have hq : 0 < q := radiusTerm_pos w
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hqt : q = 1 + t := by dsimp [q, t, radiusTerm]; ring
  have henergy : pd (ψ L) ex w ^ 2 + pd (ψ L) ey w ^ 2 =
      d ^ 2 * (4 * t) / (q * L) ^ 2 := by
    rw [pd_ψ, pd_ψ]
    simp [ex, ey, d, t, q, div_eq_mul_inv, mul_pow]
    ring
  rw [henergy]
  by_cases hw : w ∈ disc (Real.exp (2 * L))
  · have habs : |d| ≤ K := hK _
    have hd : d ^ 2 ≤ K ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) ((abs_nonneg d).trans habs)).mpr habs
    have hmul : d ^ 2 * (4 * t) ≤ K ^ 2 * (4 * q) :=
      mul_le_mul hd (by linarith) (by positivity) (sq_nonneg K)
    rw [radialWeight, indicator_of_mem hw]
    calc
      _ ≤ K ^ 2 * (4 * q) / (q * L) ^ 2 :=
        div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = _ := by
        change K ^ 2 * (4 * q) / (q * L) ^ 2 = (4 * K ^ 2 / L ^ 2) * q⁻¹
        field_simp [hq.ne', hL.ne']
  · have hlog : 2 * L < Real.log q :=
      lt_of_not_ge (fun h => hw ((Real.log_le_iff_le_exp hq).mp h))
    have hdiv : 2 < Real.log q / L := (lt_div_iff₀ hL).mpr hlog
    have harg : 1 < cutoffArg L w := by
      change 1 < Real.log q / L - 1
      linarith
    have hd : d = 0 := θ_deriv_of_one_lt harg
    simp [hd, radialWeight, indicator_of_notMem hw]

private theorem radiusTerm_polar (p : ℝ × ℝ) :
    radiusTerm (polarCoord.symm p) = 1 + p.1 ^ 2 := by
  rw [radiusTerm, polarCoord_symm_apply]
  change 1 + (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = _
  calc
    _ = 1 + p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem radialIntegral (R : ℝ) :
    (∫ r in (0 : ℝ)..R, r / (1 + r ^ 2)) = Real.log (1 + R ^ 2) / 2 := by
  have hderiv (r : ℝ) : HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2) / 2)
      (r / (1 + r ^ 2)) r := by
    have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hnonzero : 1 + r ^ 2 ≠ 0 := by positivity
    have h := ((hsquare.const_add 1).log hnonzero).div_const 2
    have heq : (2 * r) / (1 + r ^ 2) / 2 = r / (1 + r ^ 2) := by ring
    rw [← heq]
    exact h
  have hden : Continuous (fun r : ℝ => 1 + r ^ 2) := by fun_prop
  have hne (r : ℝ) : 1 + r ^ 2 ≠ 0 := by positivity
  have hcont : Continuous (fun r : ℝ => r / (1 + r ^ 2)) := continuous_id.div hden hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
    (hcont.intervalIntegrable 0 R)]
  norm_num

private theorem radialWeight_polar {R : ℝ} (hR : 0 ≤ R) (p : ℝ × ℝ)
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
    p.1 • radialWeight (1 + R ^ 2) (polarCoord.symm p) =
      (Iic R).indicator (fun r => r / (1 + r ^ 2)) p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 := by
  have hp₀ : 0 < p.1 := hp.1
  have hiff : polarCoord.symm p ∈ disc (1 + R ^ 2) ↔ p.1 ∈ Iic R := by
    change radiusTerm (polarCoord.symm p) ≤ 1 + R ^ 2 ↔ p.1 ≤ R
    rw [radiusTerm_polar, add_le_add_iff_left]
    exact sq_le_sq₀ hp₀.le hR
  by_cases h : p.1 ∈ Iic R
  · rw [radialWeight, indicator_of_mem (hiff.mpr h), indicator_of_mem h]
    simp only [radiusTerm_polar, smul_eq_mul, div_eq_mul_inv, mul_one]
  · rw [radialWeight, indicator_of_notMem (hiff.not.mpr h), indicator_of_notMem h,
      smul_zero, zero_mul]

private theorem integral_radialWeight {R : ℝ} (hR : 0 ≤ R) :
    (∫ w, radialWeight (1 + R ^ 2) w) = Real.pi * Real.log (1 + R ^ 2) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Iic R).indicator (fun r => r / (1 + r ^ 2)) p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (radialWeight_polar hR)
    _ = ((∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun r => r / (1 + r ^ 2)) r) *
        ∫ a in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul
        ((Iic R).indicator (fun r => r / (1 + r ^ 2))) (fun _ : ℝ => (1 : ℝ))
        (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
    _ = _ := by
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm (Iic R), Ioi_inter_Iic, ← intervalIntegral.integral_of_le hR, radialIntegral,
        setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      simp only [smul_eq_mul, mul_one]
      ring

private theorem integral_radialWeight_exp {L : ℝ} (hL : 0 < L) :
    (∫ w, radialWeight (Real.exp (2 * L)) w) = Real.pi * (2 * L) := by
  let R := Real.sqrt (Real.exp (2 * L) - 1)
  have h : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by positivity)
  have hR : 1 + R ^ 2 = Real.exp (2 * L) := by
    dsimp [R]
    rw [Real.sq_sqrt (sub_nonneg.mpr h)]
    ring
  rw [← hR, integral_radialWeight (Real.sqrt_nonneg _), hR, Real.log_exp]

/-- The Dirichlet energy of the logarithmic cutoff is `O(1/L)`. -/
theorem grad_bound : ∃ K : ℝ, ∀ L : ℝ, 0 < L →
    ∫ w, (pd (ψ L) ex w ^ 2 + pd (ψ L) ey w ^ 2) ≤ K / L := by
  obtain ⟨K, hK⟩ := θ_deriv_bounded
  refine ⟨8 * Real.pi * K ^ 2, fun L hL => ?_⟩
  calc
    _ ≤ ∫ w, (4 * K ^ 2 / L ^ 2) * radialWeight (Real.exp (2 * L)) w :=
      integral_mono (grad_integrable hL)
        ((radialWeight_integrable _).const_mul _) (grad_le_radialWeight hL hK)
    _ = _ := by
      rw [integral_const_mul, integral_radialWeight_exp hL]
      field_simp [hL.ne']
      ring


/-- The test functions `η_L = ψ_L ∘ Φ`. -/
def ηL (u : ℝ × ℝ → ℝ) (L : ℝ) : ℝ × ℝ → ℝ := fun z => ψ L (Φ u z)

@[simp] lemma ex_fst : ex.1 = 1 := rfl
@[simp] lemma ex_snd : ex.2 = 0 := rfl
@[simp] lemma ey_fst : ey.1 = 0 := rfl
@[simp] lemma ey_snd : ey.2 = 1 := rfl

lemma const_of_hasFDerivAt {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hf : ∀ z, HasFDerivAt f (f' z) z) (h1 : ∀ z, f' z ex = 0) (h2 : ∀ z, f' z ey = 0)
    (z : ℝ × ℝ) : f z = f 0 := by
  have hd : ∀ z, fderiv ℝ f z = 0 := fun z => by
    rw [(hf z).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [clm_decomp, h1, h2]; simp
  exact is_const_of_fderiv_eq_zero (fun z => (hf z).differentiableAt) hd z 0

structure Hyp (u : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 4 u
  eqn : ∀ z, aa u z * cc u z + bb u z ^ 2 = 1
  apos : ∀ z, 0 < aa u z
  bsmall : ∀ z, 2 * bb u z ^ 2 < 1

namespace Hyp

variable {u : ℝ × ℝ → ℝ} (H : Hyp u)
include H

lemma c2 : ContDiff ℝ 2 u := H.smooth.of_le (by norm_num)

lemma d1 (v : ℝ × ℝ) : ContDiff ℝ 3 (pd u v) := contDiff_pd H.smooth (by norm_num) v

lemma d2 (v w : ℝ × ℝ) : ContDiff ℝ 2 (pd (pd u v) w) := contDiff_pd (H.d1 v) (by norm_num) w

lemma aa_c2 : ContDiff ℝ 2 (aa u) := H.d2 _ _
lemma bb_c2 : ContDiff ℝ 2 (bb u) := H.d2 _ _
lemma cc_c2 : ContDiff ℝ 2 (cc u) := H.d2 _ _

lemma cpos (z : ℝ × ℝ) : 0 < cc u z := by
  have h1 := H.eqn z; have h2 := H.apos z; have h3 := H.bsmall z
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h2.le hc]

lemma bb_eq : pd (pd u ex) ey = bb u := pd_comm H.c2 _ _

/-- `a_y = b_x`. -/
lemma rel1 : pd (aa u) ey = pd (bb u) ex := by
  unfold aa
  rw [pd_comm ((H.d1 ex).of_le (by norm_num)) ex ey, H.bb_eq]

/-- `c_x = b_y`. -/
lemma rel2 : pd (cc u) ex = pd (bb u) ey := by
  unfold cc bb
  rw [pd_comm ((H.d1 ey).of_le (by norm_num)) ey ex]


lemma eqn_pd (v z : ℝ × ℝ) :
    pd (aa u) v z * cc u z + aa u z * pd (cc u) v z + 2 * bb u z * pd (bb u) v z = 0 := by
  have hA := hfd H.aa_c2 (by norm_num) z
  have hB := hfd H.bb_c2 (by norm_num) z
  have hC := hfd H.cc_c2 (by norm_num) z
  have h := (hA.mul hC).add (hB.mul hB)
  have hconst : (fun z => aa u z * cc u z + bb u z * bb u z) = fun _ => (1:ℝ) := by
    funext z; rw [← H.eqn z]; ring
  have h' : HasFDerivAt (fun z => aa u z * cc u z + bb u z * bb u z) (0 : ℝ × ℝ →L[ℝ] ℝ) z := by
    rw [hconst]; exact hasFDerivAt_const _ _
  have := congrArg (fun L => L v) (h.unique h')
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.zero_apply] at this
  simp only [pd]
  linear_combination this

def ss (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := (fun z => Real.log (cc u z)) - fun z => Real.log (aa u z)

lemma ss_c2 : ContDiff ℝ 2 (ss u) := by
  unfold ss
  exact (H.cc_c2.log fun z => (H.cpos z).ne').sub (H.aa_c2.log fun z => (H.apos z).ne')

lemma pd_ss (v z : ℝ × ℝ) :
    pd (ss u) v z = pd (cc u) v z / cc u z - pd (aa u) v z / aa u z := by
  have hA := hfd H.aa_c2 (by norm_num) z
  have hC := hfd H.cc_c2 (by norm_num) z
  have h := (hC.log (H.cpos z).ne').sub (hA.log (H.apos z).ne')
  simp only [pd, ss]
  rw [h.fderiv]
  simp
  ring

lemma key (z : ℝ × ℝ) (p1 p2 : ℝ) :
    qf u z p1 p2 (pd (bb u) ex z) (pd (bb u) ey z)
      = (p2 * pd (ss u) ex z - p1 * pd (ss u) ey z) / 2 := by
  have e1 := H.eqn_pd ex z
  have e2 := H.eqn_pd ey z
  have r1 := congrFun H.rel1 z
  have r2 := congrFun H.rel2 z
  have ha := (H.apos z).ne'
  have hc := (H.cpos z).ne'
  rw [H.pd_ss, H.pd_ss]
  have hax : pd (aa u) ex z = -(aa u z * pd (bb u) ey z + 2 * bb u z * pd (bb u) ex z) / cc u z := by
    field_simp; rw [r2] at e1; linarith
  have hcy : pd (cc u) ey z = -(cc u z * pd (bb u) ex z + 2 * bb u z * pd (bb u) ey z) / aa u z := by
    field_simp; rw [r1] at e2; linarith
  rw [hax, hcy, r1, r2]
  unfold qf
  field_simp
  ring

lemma ibp (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z, (pd φ ey z * pd (ss u) ex z - pd φ ex z * pd (ss u) ey z) = 0 := by
  have hs1 : ContDiff ℝ 1 (pd (ss u) ex) := contDiff_pd H.ss_c2 (by norm_num) ex
  have hs2 : ContDiff ℝ 1 (pd (ss u) ey) := contDiff_pd H.ss_c2 (by norm_num) ey
  have hφc : Continuous φ := hφ.continuous
  have hφ' : ∀ v, Continuous (pd φ v) := fun v => (contDiff_pd hφ (m := 0) (by norm_num) v).continuous
  have hs' : ∀ v w, Continuous (pd (pd (ss u) v) w) := fun v w =>
    (contDiff_pd (contDiff_pd H.ss_c2 (m := 1) (by norm_num) v) (m := 0) (by norm_num) w).continuous
  have hcd : ∀ v, HasCompactSupport (pd φ v) := fun v => hc.fderiv_apply (𝕜 := ℝ) v
  have int1 : ∀ v w, Integrable (fun z => pd (pd (ss u) v) w z * φ z) := fun v w =>
    ((hs' v w).mul hφc).integrable_of_hasCompactSupport hc.mul_left
  have int2 : ∀ v w, Integrable (fun z => pd (ss u) v z * pd φ w z) := fun v w =>
    ((contDiff_pd H.ss_c2 (m := 0) (by norm_num) v).continuous.mul (hφ' w)).integrable_of_hasCompactSupport
      (hcd w).mul_left
  have int3 : ∀ v, Integrable (fun z => pd (ss u) v z * φ z) := fun v =>
    ((contDiff_pd H.ss_c2 (m := 0) (by norm_num) v).continuous.mul hφc).integrable_of_hasCompactSupport
      hc.mul_left
  have I1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := pd (ss u) ex) (g := φ) (v := ey) (int1 ex ey) (int2 ex ey) (int3 ex)
    (fun z _ => hs1.differentiable one_ne_zero z) (fun z _ => hφ.differentiable one_ne_zero z)
  have I2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := pd (ss u) ey) (g := φ) (v := ex) (int1 ey ex) (int2 ey ex) (int3 ey)
    (fun z _ => hs2.differentiable one_ne_zero z) (fun z _ => hφ.differentiable one_ne_zero z)
  have hcomm := pd_comm H.ss_c2 ex ey
  have e : (fun z => pd φ ey z * pd (ss u) ex z - pd φ ex z * pd (ss u) ey z)
      = fun z => pd (ss u) ex z * pd φ ey z - pd (ss u) ey z * pd φ ex z := by
    funext z; ring
  rw [e, integral_sub (int2 ex ey) (int2 ey ex)]
  have hc' : ∀ x, fderiv ℝ (pd (ss u) ex) x ey = fderiv ℝ (pd (ss u) ey) x ex :=
    fun x => congrFun hcomm x
  simp only [pd] at I1 I2 ⊢
  rw [I1, I2]
  simp only [hc']
  ring


lemma qf_nonneg (z : ℝ × ℝ) (v1 v2 : ℝ) : 0 ≤ qf u z v1 v2 v1 v2 := by
  have ha := H.apos z; have hc := H.cpos z; have he := H.eqn z; have hb := H.bsmall z
  unfold qf
  apply div_nonneg _ (mul_pos ha hc).le
  have h1 : 0 ≤ aa u z * (cc u z * v1 * v1 + bb u z * (v1 * v2 + v2 * v1) + aa u z * v2 * v2) := by
    nlinarith [sq_nonneg (aa u z * v2 + bb u z * v1), sq_nonneg v1]
  by_contra hneg
  have hneg := not_le.mp hneg
  nlinarith [mul_neg_of_pos_of_neg ha hneg]

lemma qf_pos (z : ℝ × ℝ) (v1 v2 : ℝ) (h : v1 ≠ 0 ∨ v2 ≠ 0) : 0 < qf u z v1 v2 v1 v2 := by
  have ha := H.apos z; have hc := H.cpos z; have he := H.eqn z; have hb := H.bsmall z
  unfold qf
  apply div_pos _ (mul_pos ha hc)
  have h1 : 0 < aa u z * (cc u z * v1 * v1 + bb u z * (v1 * v2 + v2 * v1) + aa u z * v2 * v2) := by
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (aa u z * v2 + bb u z * v1)]
    · by_cases h' : v1 = 0
      · subst h'
        have := sq_pos_of_ne_zero h
        nlinarith [mul_pos ha (mul_pos ha this)]
      · have := sq_pos_of_ne_zero h'
        nlinarith [sq_nonneg (aa u z * v2 + bb u z * v1)]
  by_contra hneg
  have hneg := not_lt.mp hneg
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hneg]

lemma qf_cont (f1 f2 g1 g2 : ℝ × ℝ → ℝ) (h1 : Continuous f1) (h2 : Continuous f2)
    (h3 : Continuous g1) (h4 : Continuous g2) :
    Continuous (fun z => qf u z (f1 z) (f2 z) (g1 z) (g2 z)) := by
  have ca : Continuous (aa u) := H.aa_c2.continuous
  have cb : Continuous (bb u) := H.bb_c2.continuous
  have cc' : Continuous (cc u) := H.cc_c2.continuous
  unfold qf
  exact Continuous.div ((((cc'.mul h1).mul h3).add (cb.mul ((h1.mul h4).add (h2.mul h3)))).add
    ((ca.mul h2).mul h4)) (ca.mul cc') (fun z => (mul_pos (H.apos z) (H.cpos z)).ne')

lemma energy (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    ∫ z, η z ^ 2 * qf u z (pd (bb u) ex z) (pd (bb u) ey z) (pd (bb u) ex z) (pd (bb u) ey z)
      ≤ 4 * ∫ z, bb u z ^ 2 * qf u z (pd η ex z) (pd η ey z) (pd η ex z) (pd η ey z) := by
  set φ : ℝ × ℝ → ℝ := fun z => η z * η z * bb u z with hφdef
  have hB1 : ContDiff ℝ 1 (bb u) := H.bb_c2.of_le (by norm_num)
  have hφ : ContDiff ℝ 1 φ := (hη.mul hη).mul hB1
  have hφc : HasCompactSupport φ := vanish_cs hc (fun z hz => by simp [φ, eq_off hz])
  have hpd : ∀ v z, pd φ v z = 2 * η z * pd η v z * bb u z + η z ^ 2 * pd (bb u) v z := by
    intro v z
    have h1 := hfd hη one_ne_zero z
    have h2 := hfd hB1 one_ne_zero z
    have h := (h1.mul h1).mul h2
    show fderiv ℝ (η * η * bb u) z v = _
    rw [h.fderiv]
    simp [pd]
    ring
  have hts : tsupport φ ⊆ tsupport η :=
    (tsupport_mul_subset_left (f := η * η) (g := bb u)).trans tsupport_mul_subset_left
  have cη : Continuous η := hη.continuous
  have cη' : ∀ v, Continuous (pd η v) := fun v => (contDiff_pd hη (m := 0) (by norm_num) v).continuous
  have cb : Continuous (bb u) := H.bb_c2.continuous
  have cb' : ∀ v, Continuous (pd (bb u) v) :=
    fun v => (contDiff_pd H.bb_c2 (m := 0) (by norm_num) v).continuous
  have cφ' : ∀ v, Continuous (pd φ v) := fun v => (contDiff_pd hφ (m := 0) (by norm_num) v).continuous
  -- the three integrands
  set F1 : ℝ × ℝ → ℝ := fun z =>
    η z ^ 2 * qf u z (pd (bb u) ex z) (pd (bb u) ey z) (pd (bb u) ex z) (pd (bb u) ey z) with hF1
  set F2 : ℝ × ℝ → ℝ := fun z =>
    bb u z ^ 2 * qf u z (pd η ex z) (pd η ey z) (pd η ex z) (pd η ey z) with hF2
  set F3 : ℝ × ℝ → ℝ := fun z =>
    qf u z (pd φ ex z) (pd φ ey z) (pd (bb u) ex z) (pd (bb u) ey z) with hF3
  have i1 : Integrable F1 := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (cη.pow 2).mul (H.qf_cont _ _ _ _ (cb' ex) (cb' ey) (cb' ex) (cb' ey))
    · exact vanish_cs hc (fun z hz => by simp [F1, eq_off hz])
  have i2 : Integrable F2 := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (cb.pow 2).mul (H.qf_cont _ _ _ _ (cη' ex) (cη' ey) (cη' ex) (cη' ey))
    · exact vanish_cs hc (fun z hz => by simp [F2, qf, pd_off hz])
  have i3 : Integrable F3 := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact H.qf_cont _ _ _ _ (cφ' ex) (cφ' ey) (cb' ex) (cb' ey)
    · exact vanish_cs hc (fun z hz => by
        have : z ∉ tsupport φ := fun h => hz (hts h)
        simp [F3, qf, pd_off this])
  have hint3 : ∫ z, F3 z = 0 := by
    have : F3 = fun z => (pd φ ey z * pd (ss u) ex z - pd φ ex z * pd (ss u) ey z) / 2 := by
      funext z; simp only [F3]; rw [H.key]
    rw [this, integral_div, H.ibp φ hφ hφc, zero_div]
  have hpt : ∀ z, (1 / 2) * F1 z - 2 * F2 z ≤ F3 z := by
    intro z
    have hq := H.qf_nonneg z (η z * pd (bb u) ex z + 2 * bb u z * pd η ex z)
      (η z * pd (bb u) ey z + 2 * bb u z * pd η ey z)
    have ha := H.apos z; have hcz := H.cpos z
    have e : F3 z - ((1 / 2) * F1 z - 2 * F2 z) = (1 / 2) * qf u z
        (η z * pd (bb u) ex z + 2 * bb u z * pd η ex z)
        (η z * pd (bb u) ey z + 2 * bb u z * pd η ey z)
        (η z * pd (bb u) ex z + 2 * bb u z * pd η ex z)
        (η z * pd (bb u) ey z + 2 * bb u z * pd η ey z) := by
      simp only [F1, F2, F3, qf, hpd]
      field_simp
      ring
    linarith
  have hmono : ∫ z, ((1 / 2) * F1 z - 2 * F2 z) ≤ ∫ z, F3 z :=
    integral_mono ((i1.const_mul _).sub (i2.const_mul _)) i3 hpt
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    hint3] at hmono
  linarith


/-! ### Properness of `Φ = (u_x, y)` -/

lemma babs (z : ℝ × ℝ) : |bb u z| ≤ 1 := by
  have := H.bsmall z
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (bb u z + 1), sq_nonneg (bb u z - 1)]

lemma diff1 (v z : ℝ × ℝ) : DifferentiableAt ℝ (pd u v) z :=
  ((H.d1 v).differentiable (by norm_num)) z

lemma sx1 (x y : ℝ) : HasDerivAt (fun t => pd u ex (t, y)) (aa u (x, y)) x :=
  hasDerivAt_slice1 (H.diff1 ex _)

lemma sy1 (x y : ℝ) : HasDerivAt (fun t => pd u ex (x, t)) (bb u (x, y)) y := by
  have := hasDerivAt_slice2 (H.diff1 ex (x, y)); rwa [H.bb_eq] at this

lemma sx2 (x y : ℝ) : HasDerivAt (fun t => pd u ey (t, y)) (bb u (x, y)) x :=
  hasDerivAt_slice1 (H.diff1 ey _)

lemma sy2 (x y : ℝ) : HasDerivAt (fun t => pd u ey (x, t)) (cc u (x, y)) y :=
  hasDerivAt_slice2 (H.diff1 ey _)

lemma lip (x y y' : ℝ) : |pd u ex (x, y) - pd u ex (x, y')| ≤ |y - y'| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => pd u ex (x, t))
    (f' := fun t => bb u (x, t)) (s := univ) (x := y') (y := y) (C := 1)
    (fun t _ => (H.sy1 x t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using H.babs (x, t))
    convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

lemma smono1 (y : ℝ) : StrictMono (fun t => pd u ex (t, y)) :=
  strictMono_of_deriv_pos (fun t => by rw [(H.sx1 t y).deriv]; exact H.apos _)

lemma smono2 (x : ℝ) : StrictMono (fun t => pd u ey (x, t)) :=
  strictMono_of_deriv_pos (fun t => by rw [(H.sy2 x t).deriv]; exact H.cpos _)

def FF (u : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..1, pd u ex (x, t)
def CC (u : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := pd u ey (x, 1) - pd u ey (x, 0)

lemma FF_deriv (x : ℝ) : HasDerivAt (FF u) (∫ t in (0:ℝ)..1, aa u (x, t)) x := by
  have ca : Continuous (aa u) := H.aa_c2.continuous
  have c1 : Continuous (pd u ex) := (H.d1 ex).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (x - 1) (x + 1) ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn ca.continuousOn
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := fun x t => pd u ex (x, t)) (F' := fun x t => aa u (x, t)) (x₀ := x)
    (s := Icc (x - 1) (x + 1)) (bound := fun _ => M)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x' => (cslice c1 x').aestronglyMeasurable)
    ((cslice c1 x).intervalIntegrable _ _)
    ((cslice ca x).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x' hx' => hM (x', t) ⟨hx', by
      rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x' _ => H.sx1 x' t)
  exact this.2

lemma int_cc (x : ℝ) : ∫ t in (0:ℝ)..1, cc u (x, t) = CC u x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => pd u ey (x, t))
    (fun t _ => H.sy2 x t) ((cslice H.cc_c2.continuous x).intervalIntegrable _ _)]
  rfl

lemma CC_pos (x : ℝ) : 0 < CC u x := by
  have := H.smono2 x (zero_lt_one' ℝ)
  simp only at this
  unfold CC; linarith

lemma CC_deriv (x : ℝ) : HasDerivAt (CC u) (bb u (x, 1) - bb u (x, 0)) x :=
  (H.sx2 x 1).sub (H.sx2 x 0)

lemma CC_le (x : ℝ) : CC u x ≤ CC u 0 + 2 * |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := CC u)
    (f' := fun t => bb u (t, 1) - bb u (t, 0)) (s := univ) (x := 0) (y := x) (C := 2)
    (fun t _ => (H.CC_deriv t).hasDerivWithinAt) (fun t _ => by
      have h1 := abs_le.mp (H.babs (t, 1)); have h0 := abs_le.mp (H.babs (t, 0))
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2])
    convex_univ (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  linarith [le_abs_self (CC u x - CC u 0)]

lemma int_aa_lb (x : ℝ) : 1 / (4 * CC u x) ≤ ∫ t in (0:ℝ)..1, aa u (x, t) := by
  have hC := H.CC_pos x
  have ca := cslice H.aa_c2.continuous x
  have cc' := cslice H.cc_c2.continuous x
  have hpt : ∀ t ∈ Icc (0:ℝ) 1, (fun _ => (1:ℝ)) t ≤
      (fun t => 2 * CC u x * aa u (x, t) + cc u (x, t) / (2 * CC u x)) t := by
    intro t _
    have ha := H.apos (x, t); have hc := H.cpos (x, t); have he := H.eqn (x, t)
    have hb := H.bsmall (x, t)
    have hα : 0 < 2 * CC u x * aa u (x, t) := by positivity
    have hβ : 0 < cc u (x, t) / (2 * CC u x) := by positivity
    have hαβ : (2 * CC u x * aa u (x, t)) * (cc u (x, t) / (2 * CC u x))
        = aa u (x, t) * cc u (x, t) := by field_simp
    nlinarith [sq_nonneg (2 * CC u x * aa u (x, t) - cc u (x, t) / (2 * CC u x))]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
    (((ca.const_mul (2 * CC u x)).add (cc'.div_const (2 * CC u x))).intervalIntegrable 0 1) hpt
  simp only [Pi.add_apply] at hmono
  rw [intervalIntegral.integral_add ((ca.const_mul _).intervalIntegrable _ _)
    ((cc'.div_const _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, H.int_cc] at hmono
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
  have h2 : CC u x / (2 * CC u x) = 1 / 2 := by field_simp
  rw [h2] at hmono
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma FF_cont : Continuous (FF u) :=
  continuous_iff_continuousAt.2 fun x => (H.FF_deriv x).continuousAt

lemma FF_lb_top (x : ℝ) (hx : 0 ≤ x) :
    FF u 0 + (Real.log (CC u 0 + 2 * x) - Real.log (CC u 0)) / 8 ≤ FF u x := by
  have hC0 := H.CC_pos 0
  have hG : MonotoneOn (fun x => FF u x - Real.log (CC u 0 + 2 * x) / 8) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun x => (∫ t in (0:ℝ)..1, aa u (x, t)) - 1 / (4 * (CC u 0 + 2 * x)))
    · apply H.FF_cont.continuousOn.sub
      apply ContinuousOn.div_const
      apply ContinuousOn.log (by fun_prop)
      intro x hx; simp only [mem_Ici] at hx; positivity
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0:ℝ) < x := hx
      have h2 : HasDerivAt (fun x => Real.log (CC u 0 + 2 * x) / 8)
          (1 / (4 * (CC u 0 + 2 * x))) x := by
        have := ((((hasDerivAt_id' x).const_mul 2).const_add (CC u 0)).log
          (by positivity)).div_const 8
        have hp : 0 < CC u 0 + 2 * x := by positivity
        refine this.congr_deriv ?_
        rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
        ring
      exact ((H.FF_deriv x).sub h2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0:ℝ) < x := hx
      have h1 := H.int_aa_lb x
      have h2 := H.CC_le x
      rw [abs_of_pos hx'] at h2
      have h3 : 1 / (4 * (CC u 0 + 2 * x)) ≤ 1 / (4 * CC u x) :=
        one_div_le_one_div_of_le (by linarith [H.CC_pos x]) (by linarith)
      linarith
  have := hG (mem_Ici.2 le_rfl) hx hx
  simp only [mul_zero, add_zero] at this
  linarith

lemma FF_ub_bot (x : ℝ) (hx : x ≤ 0) :
    FF u x ≤ FF u 0 + (Real.log (CC u 0) - Real.log (CC u 0 - 2 * x)) / 8 := by
  have hC0 := H.CC_pos 0
  have hG : MonotoneOn (fun x => FF u x + Real.log (CC u 0 - 2 * x) / 8) (Iic 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (f' := fun x => (∫ t in (0:ℝ)..1, aa u (x, t)) - 1 / (4 * (CC u 0 - 2 * x)))
    · apply H.FF_cont.continuousOn.add
      apply ContinuousOn.div_const
      apply ContinuousOn.log (by fun_prop)
      intro x hx; simp only [mem_Iic] at hx; linarith
    · intro x hx
      rw [interior_Iic] at hx
      have hx' : x < 0 := hx
      have h2 : HasDerivAt (fun x => Real.log (CC u 0 - 2 * x) / 8)
          (-(1 / (4 * (CC u 0 - 2 * x)))) x := by
        have := ((((hasDerivAt_id' x).const_mul 2).const_sub (CC u 0)).log
          (by linarith)).div_const 8
        have hp : 0 < CC u 0 - 2 * x := by linarith
        refine this.congr_deriv ?_
        rw [div_div, neg_div, neg_inj, div_eq_div_iff (by positivity) (by positivity)]
        ring
      exact (((H.FF_deriv x).add h2).congr_deriv (by ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      have hx' : x < 0 := hx
      have h1 := H.int_aa_lb x
      have h2 := H.CC_le x
      rw [abs_of_neg hx'] at h2
      have h3 : 1 / (4 * (CC u 0 - 2 * x)) ≤ 1 / (4 * CC u x) :=
        one_div_le_one_div_of_le (by linarith [H.CC_pos x]) (by linarith)
      linarith
  have := hG hx (mem_Iic.2 le_rfl) hx
  simp only [mul_zero, sub_zero] at this
  linarith

lemma FF_le (x : ℝ) : FF u x ≤ pd u ex (x, 0) + 1 := by
  have hpt : ∀ t ∈ Icc (0:ℝ) 1, pd u ex (x, t) ≤ (fun _ => pd u ex (x, 0) + 1) t := by
    intro t ht
    have h := H.lip x t 0
    rw [sub_zero, abs_of_nonneg ht.1] at h
    simp only
    linarith [le_abs_self (pd u ex (x, t) - pd u ex (x, 0)), ht.2]
  have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((cslice (H.d1 ex).continuous x).intervalIntegrable _ _) intervalIntegrable_const hpt
  simpa [FF] using this

lemma FF_ge (x : ℝ) : pd u ex (x, 0) - 1 ≤ FF u x := by
  have hpt : ∀ t ∈ Icc (0:ℝ) 1, (fun _ => pd u ex (x, 0) - 1) t ≤ pd u ex (x, t) := by
    intro t ht
    have h := H.lip x t 0
    rw [sub_zero, abs_of_nonneg ht.1] at h
    simp only
    linarith [neg_abs_le (pd u ex (x, t) - pd u ex (x, 0)), ht.2]
  have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
    ((cslice (H.d1 ex).continuous x).intervalIntegrable _ _) hpt
  simpa [FF] using this

lemma ux_top : Tendsto (fun x => pd u ex (x, 0)) atTop atTop := by
  have hC0 := H.CC_pos 0
  have t1 : Tendsto (fun x : ℝ => CC u 0 + 2 * x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop two_pos)
  have t2 := tendsto_atTop_add_const_left atTop (FF u 0 - 1)
    ((tendsto_atTop_add_const_right atTop (-Real.log (CC u 0))
      (Real.tendsto_log_atTop.comp t1)).atTop_div_const (by norm_num : (0:ℝ) < 8))
  refine tendsto_atTop_mono' atTop ?_ t2
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h1 := H.FF_lb_top x hx
  have h2 := H.FF_le x
  simp only [Function.comp_apply]
  linarith

lemma ux_bot : Tendsto (fun x => pd u ex (x, 0)) atBot atBot := by
  have hC0 := H.CC_pos 0
  have t1 : Tendsto (fun x : ℝ => CC u 0 - 2 * x) atBot atTop := by
    have := tendsto_atTop_add_const_left atBot (CC u 0)
      (tendsto_neg_atBot_atTop.const_mul_atTop two_pos)
    refine this.congr (fun x => ?_)
    ring
  have t2 := (Real.tendsto_log_atTop.comp t1).atTop_div_const (by norm_num : (0:ℝ) < 8)
  have t3 := tendsto_atBot_add_const_left atBot (FF u 0 + Real.log (CC u 0) / 8 + 1)
    (tendsto_neg_atTop_atBot.comp t2)
  refine tendsto_atBot_mono' atBot ?_ t3
  filter_upwards [eventually_le_atBot 0] with x hx
  have h1 := H.FF_ub_bot x hx
  have h2 := H.FF_ge x
  simp only [Function.comp_apply]
  linarith

lemma slice_top (y : ℝ) : Tendsto (fun x => pd u ex (x, y)) atTop atTop := by
  refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-|y|) H.ux_top)
  have h := H.lip x y 0
  rw [sub_zero] at h
  linarith [neg_abs_le (pd u ex (x, y) - pd u ex (x, 0))]

lemma slice_bot (y : ℝ) : Tendsto (fun x => pd u ex (x, y)) atBot atBot := by
  refine tendsto_atBot_mono (fun x => ?_) (tendsto_atBot_add_const_right _ (|y|) H.ux_bot)
  have h := H.lip x y 0
  rw [sub_zero] at h
  linarith [le_abs_self (pd u ex (x, y) - pd u ex (x, 0))]

lemma proper (T : ℝ) : ∃ K, ∀ z : ℝ × ℝ, pd u ex z ^ 2 + z.2 ^ 2 ≤ T → |z.1| ≤ K := by
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (tendsto_atTop.1 H.ux_top (2 * T + 3))
  obtain ⟨X2, hX2⟩ := eventually_atBot.1 (tendsto_atBot.1 H.ux_bot (-(2 * T + 3)))
  refine ⟨|X1| + |X2|, fun z hz => ?_⟩
  obtain ⟨x, y⟩ := z
  simp only at hz ⊢
  have hy : |y| ≤ T + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (pd u ex (x, y)), sq_nonneg (y + 1), sq_nonneg (y - 1)]
  have hp : |pd u ex (x, y)| ≤ T + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg y, sq_nonneg (pd u ex (x, y) + 1),
      sq_nonneg (pd u ex (x, y) - 1)]
  have hl := H.lip x y 0
  rw [sub_zero] at hl
  rw [abs_le] at hp hl ⊢
  constructor
  · by_contra h
    have h := not_le.mp h
    have hx : x ≤ X2 := by linarith [neg_abs_le X2, abs_nonneg X1]
    have := hX2 x hx
    linarith
  · by_contra h
    have h := not_le.mp h
    have hx : X1 ≤ x := by linarith [le_abs_self X1, abs_nonneg X2]
    have := hX1 x hx
    linarith

/-! ### The map `Φ` and the change of variables -/

lemma Φ_hasFDerivAt (z : ℝ × ℝ) : HasFDerivAt (Φ u) (Φ' u z) z :=
  (H.diff1 ex z).hasFDerivAt.prodMk hasFDerivAt_snd

omit H in
lemma Φ_det (z : ℝ × ℝ) : (Φ' u z).det = aa u z := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Φ', aa, pd, ex]

lemma Φ_bij : Function.Bijective (Φ u) := by
  constructor
  · intro z z' h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨x, y⟩ := z; obtain ⟨x', y'⟩ := z'
    simp only at h1 h2
    subst h2
    have := (H.smono1 y).injective h1
    simp [this]
  · intro w
    obtain ⟨x, hx⟩ := Continuous.surjective (cslice' (H.d1 ex).continuous w.2)
      (H.slice_top w.2) (H.slice_bot w.2) w.1
    exact ⟨(x, w.2), by simp [Φ, hx]⟩

lemma change_var (g : ℝ × ℝ → ℝ) : ∫ z, aa u z * g (Φ u z) = ∫ w, g w := by
  have := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun z _ => (H.Φ_hasFDerivAt z).hasFDerivWithinAt) H.Φ_bij.injective.injOn g
  rw [image_univ, H.Φ_bij.surjective.range_eq] at this
  have e : ∀ z, |(Φ' u z).det| • g (Φ u z) = aa u z * g (Φ u z) := fun z => by
    rw [Φ_det, abs_of_pos (H.apos z), smul_eq_mul]
  simp only [e, Measure.restrict_univ] at this
  exact this.symm

lemma change_var_int {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun z => aa u z * g (Φ u z)) := by
  have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := Φ u) (f' := Φ' u)
    (fun z _ => (H.Φ_hasFDerivAt z).hasFDerivWithinAt) H.Φ_bij.injective.injOn g).1
  rw [image_univ, H.Φ_bij.surjective.range_eq, integrableOn_univ, integrableOn_univ] at this
  have e : ∀ z, |(Φ' u z).det| • g (Φ u z) = aa u z * g (Φ u z) := fun z => by
    rw [Φ_det, abs_of_pos (H.apos z), smul_eq_mul]
  simpa only [e] using this hg


/-! ### The test functions and the final contradiction -/

lemma Φ_c1 : ContDiff ℝ 1 (Φ u) :=
  ((H.d1 ex).of_le (by norm_num)).prodMk contDiff_snd

lemma η_c1 (L : ℝ) : ContDiff ℝ 1 (ηL u L) := (ψ_contDiff L).comp H.Φ_c1

lemma η_cs {L : ℝ} (hL : 0 < L) : HasCompactSupport (ηL u L) := by
  obtain ⟨K, hK⟩ := H.proper (Real.exp (2 * L))
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (K + Real.exp (2 * L) + 1)) ?_
  intro z hz
  by_cases h : 2 * L ≤ Real.log (1 + (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2)
  · exact ψ_eq_zero hL (Φ u z) h
  · exfalso
    apply hz
    have h' := not_le.mp h
    have he := Real.exp_pos (2 * L)
    have hpos : 0 < 1 + (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2 := by positivity
    have hlt : 1 + (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2 < Real.exp (2 * L) := by
      rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.2 h'
    have hT : pd u ex z ^ 2 + z.2 ^ 2 ≤ Real.exp (2 * L) := by
      change (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2 ≤ _; linarith
    have hx := hK z hT
    have hy : |z.2| ≤ Real.exp (2 * L) + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (pd u ex z), sq_nonneg (z.2 + 1),
        sq_nonneg (z.2 - 1)]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by linarith) (by linarith [abs_nonneg z.1])

omit H in
lemma Φ'_ex (z : ℝ × ℝ) : Φ' u z ex = (aa u z, 0) := rfl

lemma Φ'_ey (z : ℝ × ℝ) : Φ' u z ey = (bb u z, 1) := by
  refine Prod.ext ?_ rfl
  exact congrFun H.bb_eq z

lemma η_fderiv (L : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (ηL u L) z = (fderiv ℝ (ψ L) (Φ u z)).comp (Φ' u z) :=
  ((hfd (ψ_contDiff L) one_ne_zero (Φ u z)).comp z (H.Φ_hasFDerivAt z)).fderiv

lemma pd_η_ex (L : ℝ) (z : ℝ × ℝ) :
    pd (ηL u L) ex z = aa u z * pd (ψ L) ex (Φ u z) := by
  show fderiv ℝ (ηL u L) z ex = _
  rw [H.η_fderiv, ContinuousLinearMap.comp_apply, Φ'_ex,
    clm_decomp (fderiv ℝ (ψ L) (Φ u z)) (aa u z, 0)]
  simp [pd]

lemma pd_η_ey (L : ℝ) (z : ℝ × ℝ) :
    pd (ηL u L) ey z = bb u z * pd (ψ L) ex (Φ u z) + pd (ψ L) ey (Φ u z) := by
  show fderiv ℝ (ηL u L) z ey = _
  rw [H.η_fderiv, ContinuousLinearMap.comp_apply, H.Φ'_ey,
    clm_decomp (fderiv ℝ (ψ L) (Φ u z)) (bb u z, 1)]
  simp [pd]

lemma pt_bound (z : ℝ × ℝ) (P Q : ℝ) :
    bb u z ^ 2 * qf u z (aa u z * P) (bb u z * P + Q) (aa u z * P) (bb u z * P + Q)
      ≤ 4 * (aa u z * (P ^ 2 + Q ^ 2)) := by
  have ha := H.apos z; have hc := H.cpos z; have he := H.eqn z; have hb := H.bsmall z
  unfold qf
  rw [mul_div_assoc', div_le_iff₀ (mul_pos ha hc)]
  have hN : cc u z * (aa u z * P) * (aa u z * P) + bb u z * ((aa u z * P) * (bb u z * P + Q)
      + (bb u z * P + Q) * (aa u z * P)) + aa u z * (bb u z * P + Q) * (bb u z * P + Q)
      = aa u z * ((1 + 2 * bb u z ^ 2) * P ^ 2 + 4 * bb u z * P * Q + Q ^ 2) := by
    linear_combination (aa u z * P ^ 2) * he
  rw [hN]
  have hB0 : 0 ≤ bb u z ^ 2 := sq_nonneg _
  have key : bb u z ^ 2 * ((1 + 2 * bb u z ^ 2) * P ^ 2 + 4 * bb u z * P * Q + Q ^ 2)
      ≤ 4 * (P ^ 2 + Q ^ 2) * (1 - bb u z ^ 2) := by
    nlinarith [mul_nonneg hB0 (sq_nonneg (2 * bb u z * P - Q)),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * bb u z ^ 2)
        (by linarith : (0:ℝ) ≤ 4 + 3 * bb u z ^ 2)) (sq_nonneg P),
      mul_nonneg (by linarith : (0:ℝ) ≤ 4 - 6 * bb u z ^ 2) (sq_nonneg Q)]
  have hac : aa u z * cc u z = 1 - bb u z ^ 2 := by linarith
  calc bb u z ^ 2 * (aa u z * ((1 + 2 * bb u z ^ 2) * P ^ 2 + 4 * bb u z * P * Q + Q ^ 2))
      = aa u z * (bb u z ^ 2 * ((1 + 2 * bb u z ^ 2) * P ^ 2 + 4 * bb u z * P * Q + Q ^ 2)) := by
        ring
    _ ≤ aa u z * (4 * (P ^ 2 + Q ^ 2) * (1 - bb u z ^ 2)) := mul_le_mul_of_nonneg_left key ha.le
    _ = 4 * (aa u z * (P ^ 2 + Q ^ 2)) * (aa u z * cc u z) := by rw [hac]; ring

lemma grad_η_bound {L : ℝ} (hL : 0 < L) :
    ∫ z, bb u z ^ 2 * qf u z (pd (ηL u L) ex z) (pd (ηL u L) ey z) (pd (ηL u L) ex z)
      (pd (ηL u L) ey z) ≤ 4 * ∫ w, (pd (ψ L) ex w ^ 2 + pd (ψ L) ey w ^ 2) := by
  have hi := (H.change_var_int (grad_integrable hL)).const_mul 4
  have hmono := integral_mono_of_nonneg (μ := volume)
    (f := fun z => bb u z ^ 2 * qf u z (pd (ηL u L) ex z) (pd (ηL u L) ey z) (pd (ηL u L) ex z)
      (pd (ηL u L) ey z))
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (H.qf_nonneg z _ _)) hi
    (Eventually.of_forall fun z => by
      beta_reduce
      rw [H.pd_η_ex, H.pd_η_ey]
      exact H.pt_bound z _ _)
  rw [integral_const_mul, H.change_var (fun w => pd (ψ L) ex w ^ 2 + pd (ψ L) ey w ^ 2)] at hmono
  exact hmono

lemma grad_b_zero (z0 : ℝ × ℝ) : pd (bb u) ex z0 = 0 ∧ pd (bb u) ey z0 = 0 := by
  by_contra hne
  have hne' : pd (bb u) ex z0 ≠ 0 ∨ pd (bb u) ey z0 ≠ 0 := by tauto
  set F : ℝ × ℝ → ℝ := fun z =>
    qf u z (pd (bb u) ex z) (pd (bb u) ey z) (pd (bb u) ex z) (pd (bb u) ey z) with hF
  have cb' : ∀ v, Continuous (pd (bb u) v) :=
    fun v => (contDiff_pd H.bb_c2 (m := 0) (by norm_num) v).continuous
  have hFc : Continuous F := H.qf_cont _ _ _ _ (cb' ex) (cb' ey) (cb' ex) (cb' ey)
  have hF0 : 0 < F z0 := H.qf_pos z0 _ _ hne'
  have hFnn : ∀ z, 0 ≤ F z := fun z => H.qf_nonneg z _ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hFc) z0
    (show F z0 / 2 < F z0 by linarith)
  have cΦ : Continuous (fun z => (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2) := by
    have := H.Φ_c1.continuous
    exact ((continuous_fst.comp this).pow 2).add ((continuous_snd.comp this).pow 2)
  obtain ⟨C, hC⟩ := (isCompact_closedBall z0 r).exists_bound_of_continuousOn cΦ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z0 (Metric.mem_closedBall_self hr.le))
  obtain ⟨m, hm⟩ : ∃ m, m = volume.real (Metric.ball z0 r) := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [hm, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume z0 hr).ne' measure_ball_lt_top.ne
  obtain ⟨K, hK⟩ := grad_bound
  have hFm : 0 < F z0 * m := mul_pos hF0 hmpos
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = max 1 (Real.log (1 + C)) + 32 * |K| / (F z0 * m) + 1 :=
    ⟨_, rfl⟩
  have hdiv : 0 ≤ 32 * |K| / (F z0 * m) := by positivity
  have hL1 := le_max_left 1 (Real.log (1 + C))
  have hL2 := le_max_right 1 (Real.log (1 + C))
  have hL : 0 < L := by linarith
  have hLK : 32 * |K| / (F z0 * m) < L := by linarith
  have hone : ∀ z ∈ Metric.ball z0 r, ηL u L z = 1 := by
    intro z hz
    apply ψ_eq_one hL
    have h1 := hC z (Metric.ball_subset_closedBall hz)
    rw [Real.norm_eq_abs] at h1
    have h2 := le_abs_self ((Φ u z).1 ^ 2 + (Φ u z).2 ^ 2)
    have hpos : 0 < 1 + (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2 := by positivity
    calc Real.log (1 + (Φ u z).1 ^ 2 + (Φ u z).2 ^ 2) ≤ Real.log (1 + C) :=
          Real.log_le_log hpos (by linarith)
      _ ≤ L := by linarith
  have hηF_int : Integrable (fun z => ηL u L z ^ 2 * F z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((H.η_c1 L).continuous.pow 2).mul hFc
    · exact vanish_cs (H.η_cs hL) (fun z hz => by simp [eq_off hz])
  have hlow : F z0 / 2 * m ≤ ∫ z, ηL u L z ^ 2 * F z := by
    have h1 : ∫ z in Metric.ball z0 r, ηL u L z ^ 2 * F z ≤ ∫ z, ηL u L z ^ 2 * F z :=
      setIntegral_le_integral hηF_int
        (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hFnn z))
    have h2 : ∫ z in Metric.ball z0 r, (F z0 / 2) ≤ ∫ z in Metric.ball z0 r, ηL u L z ^ 2 * F z := by
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        hηF_int.integrableOn measurableSet_ball
      intro z hz
      rw [hone z hz, one_pow, one_mul]
      exact (hball hz).le
    rw [setIntegral_const, smul_eq_mul, ← hm] at h2
    linarith
  have hE : ∫ z, ηL u L z ^ 2 * F z ≤ 4 * ∫ z, bb u z ^ 2 * qf u z (pd (ηL u L) ex z)
      (pd (ηL u L) ey z) (pd (ηL u L) ex z) (pd (ηL u L) ey z) :=
    H.energy _ (H.η_c1 L) (H.η_cs hL)
  have hG := H.grad_η_bound hL
  have hKL := hK L hL
  have hup : F z0 / 2 * m ≤ 16 * (K / L) := by linarith
  have h3 : 32 * |K| < L * (F z0 * m) := (div_lt_iff₀ hFm).1 hLK
  have h5 : K / L ≤ |K| / L := by gcongr; exact le_abs_self K
  have h4 : F z0 / 2 * m * L ≤ 16 * (|K| / L) * L :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  have h6 : 16 * (|K| / L) * L = 16 * |K| := by field_simp
  have h7 : F z0 / 2 * m * L = L * (F z0 * m) / 2 := by ring
  linarith

lemma aa_grad (z : ℝ × ℝ) : pd (aa u) ex z = 0 ∧ pd (aa u) ey z = 0 := by
  obtain ⟨h1, h2⟩ := H.grad_b_zero z
  have e := H.eqn_pd ex z
  have r2 : pd (cc u) ex z = pd (bb u) ey z := congrFun H.rel2 z
  have r1 : pd (aa u) ey z = pd (bb u) ex z := congrFun H.rel1 z
  refine ⟨?_, by rw [r1, h1]⟩
  rw [r2, h2, h1] at e
  have hc := H.cpos z
  have : pd (aa u) ex z * cc u z = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

lemma cc_grad (z : ℝ × ℝ) : pd (cc u) ex z = 0 ∧ pd (cc u) ey z = 0 := by
  obtain ⟨h1, h2⟩ := H.grad_b_zero z
  have e := H.eqn_pd ey z
  have r2 : pd (cc u) ex z = pd (bb u) ey z := congrFun H.rel2 z
  have r1 : pd (aa u) ey z = pd (bb u) ex z := congrFun H.rel1 z
  refine ⟨by rw [r2, h2], ?_⟩
  rw [r1, h2, h1] at e
  have ha := H.apos z
  have : aa u z * pd (cc u) ey z = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact h

lemma quadratic : ∃ a b c d e f : ℝ, ∀ x y : ℝ,
    u (x, y) = a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f := by
  have hB : ∀ z, bb u z = bb u 0 := const_of_hasFDerivAt (fun z => hfd H.bb_c2 (by norm_num) z)
    (fun z => (H.grad_b_zero z).1) (fun z => (H.grad_b_zero z).2)
  have hA : ∀ z, aa u z = aa u 0 := const_of_hasFDerivAt (fun z => hfd H.aa_c2 (by norm_num) z)
    (fun z => (H.aa_grad z).1) (fun z => (H.aa_grad z).2)
  have hC : ∀ z, cc u z = cc u 0 := const_of_hasFDerivAt (fun z => hfd H.cc_c2 (by norm_num) z)
    (fun z => (H.cc_grad z).1) (fun z => (H.cc_grad z).2)
  have hD : ∀ z, pd u ex z = aa u 0 * z.1 + bb u 0 * z.2 + pd u ex 0 := by
    intro z
    have := const_of_hasFDerivAt (f := fun z => pd u ex z - (aa u 0 * z.1 + bb u 0 * z.2))
      (fun z => (hfd (H.d1 ex) (by norm_num) z).sub
        ((hasFDerivAt_fst.const_mul (aa u 0)).add (hasFDerivAt_snd.const_mul (bb u 0))))
      (fun z => by
        have e : fderiv ℝ (pd u ex) z ex = aa u 0 := hA z
        simp [e])
      (fun z => by
        have e : fderiv ℝ (pd u ex) z ey = bb u 0 := (congrFun H.bb_eq z).trans (hB z)
        simp [e]) z
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at this
    linarith
  have hE : ∀ z, pd u ey z = bb u 0 * z.1 + cc u 0 * z.2 + pd u ey 0 := by
    intro z
    have := const_of_hasFDerivAt (f := fun z => pd u ey z - (bb u 0 * z.1 + cc u 0 * z.2))
      (fun z => (hfd (H.d1 ey) (by norm_num) z).sub
        ((hasFDerivAt_fst.const_mul (bb u 0)).add (hasFDerivAt_snd.const_mul (cc u 0))))
      (fun z => by
        have e : fderiv ℝ (pd u ey) z ex = bb u 0 := hB z
        simp [e])
      (fun z => by
        have e : fderiv ℝ (pd u ey) z ey = cc u 0 := hC z
        simp [e]) z
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at this
    linarith
  refine ⟨aa u 0 / 2, bb u 0, cc u 0 / 2, pd u ex 0, pd u ey 0, u 0, fun x y => ?_⟩
  have := const_of_hasFDerivAt (f := fun z => u z - (aa u 0 / 2 * (z.1 * z.1)
      + bb u 0 * (z.1 * z.2) + cc u 0 / 2 * (z.2 * z.2) + pd u ex 0 * z.1 + pd u ey 0 * z.2))
    (fun z => by
      have q1 := (hasFDerivAt_fst (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
        (hasFDerivAt_fst (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have q2 := (hasFDerivAt_fst (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
        (hasFDerivAt_snd (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have q3 := (hasFDerivAt_snd (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul
        (hasFDerivAt_snd (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have q4 := (hasFDerivAt_fst (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (pd u ex 0)
      have q5 := (hasFDerivAt_snd (p := z) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (pd u ey 0)
      exact (hfd H.smooth (by norm_num) z).sub
        ((((q1.const_mul (aa u 0 / 2)).add (q2.const_mul (bb u 0))).add
          (q3.const_mul (cc u 0 / 2))).add q4 |>.add q5))
    (fun z => by
      have e : fderiv ℝ u z ex = aa u 0 * z.1 + bb u 0 * z.2 + pd u ex 0 := hD z
      simp [e]; ring)
    (fun z => by
      have e : fderiv ℝ u z ey = bb u 0 * z.1 + cc u 0 * z.2 + pd u ey 0 := hE z
      simp [e]; ring) (x, y)
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at this
  linear_combination this

end Hyp

end

end QEDE107Proof

open QEDE107Proof in
theorem solution : OpenProblems.QEDE107.Claim := by
  intro u hu h
  have c2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have ea : ∀ p, aa u p = OpenProblems.QEDE107.secondPartial u p
      OpenProblems.QEDE107.ex OpenProblems.QEDE107.ex := fun p => pd_pd c2 _ _ _
  have eb : ∀ p, bb u p = OpenProblems.QEDE107.secondPartial u p
      OpenProblems.QEDE107.ex OpenProblems.QEDE107.ey := fun p => pd_pd c2 _ _ _
  have ec : ∀ p, cc u p = OpenProblems.QEDE107.secondPartial u p
      OpenProblems.QEDE107.ey OpenProblems.QEDE107.ey := fun p => pd_pd c2 _ _ _
  have H : Hyp u :=
    { smooth := hu
      eqn := fun z => by rw [ea, eb, ec]; exact (h z).1
      apos := fun z => by rw [ea]; exact (h z).2.1
      bsmall := fun z => by rw [eb]; exact (h z).2.2 }
  exact H.quadratic
