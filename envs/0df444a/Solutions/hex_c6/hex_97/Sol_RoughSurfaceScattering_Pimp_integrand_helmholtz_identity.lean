-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_integrand_helmholtz_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T09:19:01.232426+00:00
-- url     : https://prove2.me/submissions/52a80341-70ff-4cc2-a63a-bf79f22b88cc

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set InnerProductSpace
open RoughSurfaceScattering

namespace PHI


lemma second_line (f : R2 → ℂ) (x e : R2) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ f) x e e = deriv (deriv (fun u : ℝ => f (x + u • e))) 0 := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hline : Tendsto (fun u : ℝ => x + u • e) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun u : ℝ => x + u • e) := by fun_prop
    simpa using this.tendsto 0
  have hd1 : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt (fun u : ℝ => f (x + u • e))
      (fderiv ℝ f (x + u • e) e) u := by
    filter_upwards [hline.eventually hev] with u hu
    have hl : HasDerivAt (fun u : ℝ => x + u • e) e u := by
      simpa using ((hasDerivAt_id u).smul_const e).const_add x
    exact hu.hasFDerivAt.comp_hasDerivAt u hl
  have heq : deriv (fun u : ℝ => f (x + u • e)) =ᶠ[𝓝 0] fun u => fderiv ℝ f (x + u • e) e :=
    hd1.mono fun u hu => hu.deriv
  rw [heq.deriv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl0 : HasDerivAt (fun u : ℝ => x + u • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h2 : HasDerivAt (fun u : ℝ => fderiv ℝ f (x + u • e)) (fderiv ℝ (fderiv ℝ f) x e) 0 := by
    have hD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • e) := by
      simpa using hD.hasFDerivAt
    have := hD'.comp_hasDerivAt (0 : ℝ) hl0
    simpa [Function.comp_def] using this
  have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) e)
  simp at h3
  exact h3.deriv.symm



noncomputable def Rf (a b α β u : ℝ) : ℝ := Real.sqrt ((a + α * u) ^ 2 + (b + β * u) ^ 2)
noncomputable def R1f (a b α β u : ℝ) : ℝ := (α * (a + α * u) + β * (b + β * u)) / Rf a b α β u
noncomputable def cf (a b α β u : ℝ) : ℝ := (b + β * u) / Rf a b α β u
noncomputable def c1f (a b α β u : ℝ) : ℝ :=
  (β * Rf a b α β u - (b + β * u) * R1f a b α β u) / Rf a b α β u ^ 2

lemma hasDerivAt_Rf (a b α β u : ℝ) (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) :
    HasDerivAt (Rf a b α β) (R1f a b α β u) u := by
  have h1 := ((hasDerivAt_id u).const_mul α).const_add a
  have h2 := ((hasDerivAt_id u).const_mul β).const_add b
  have hP := (h1.pow 2).add (h2.pow 2)
  have hs := hP.sqrt hu.ne'
  have hpos : 0 < Real.sqrt ((a + α * u) ^ 2 + (b + β * u) ^ 2) := Real.sqrt_pos.mpr hu
  unfold R1f; unfold Rf
  convert hs using 1
  · funext x; simp
  · simp only [id, Pi.add_apply, Pi.pow_apply]; field_simp; ring

noncomputable def R2f (a b α β u : ℝ) : ℝ :=
  ((α ^ 2 + β ^ 2) * Rf a b α β u - (α * (a + α * u) + β * (b + β * u)) * R1f a b α β u) /
    Rf a b α β u ^ 2
noncomputable def c2f (a b α β u : ℝ) : ℝ :=
  (-((b + β * u) * R2f a b α β u) * Rf a b α β u ^ 2 -
    (β * Rf a b α β u - (b + β * u) * R1f a b α β u) * (2 * Rf a b α β u * R1f a b α β u)) /
    (Rf a b α β u ^ 2) ^ 2

lemma Rf_pos (a b α β u : ℝ) (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) : 0 < Rf a b α β u :=
  Real.sqrt_pos.mpr hu

lemma hasDerivAt_cf (a b α β u : ℝ) (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) :
    HasDerivAt (cf a b α β) (c1f a b α β u) u := by
  have hq : HasDerivAt (fun u : ℝ => b + β * u) β u := by
    simpa using ((hasDerivAt_id u).const_mul β).const_add b
  have := hq.div (hasDerivAt_Rf a b α β u hu) (Rf_pos a b α β u hu).ne'
  have e : cf a b α β = (fun u : ℝ => b + β * u) / Rf a b α β := by funext x; rfl
  rw [e]; exact this

lemma hasDerivAt_R1f (a b α β u : ℝ) (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) :
    HasDerivAt (R1f a b α β) (R2f a b α β u) u := by
  have hN : HasDerivAt (fun u : ℝ => α * (a + α * u) + β * (b + β * u)) (α ^ 2 + β ^ 2) u := by
    have h1 := (((hasDerivAt_id u).const_mul α).const_add a).const_mul α
    have h2 := (((hasDerivAt_id u).const_mul β).const_add b).const_mul β
    exact (h1.add h2).congr_deriv (by ring)
  have := hN.div (hasDerivAt_Rf a b α β u hu) (Rf_pos a b α β u hu).ne'
  have e : R1f a b α β = (fun u : ℝ => α * (a + α * u) + β * (b + β * u)) / Rf a b α β := by
    funext x; rfl
  rw [e]; exact this

lemma hasDerivAt_c1f (a b α β u : ℝ) (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) :
    HasDerivAt (c1f a b α β) (c2f a b α β u) u := by
  have hR := hasDerivAt_Rf a b α β u hu
  have hq : HasDerivAt (fun u : ℝ => b + β * u) β u := by
    simpa using ((hasDerivAt_id u).const_mul β).const_add b
  have hnum := (hR.const_mul β).sub (hq.mul (hasDerivAt_R1f a b α β u hu))
  have hden := hR.pow 2
  have := hnum.div hden (pow_ne_zero 2 (Rf_pos a b α β u hu).ne')
  have e : c1f a b α β = ((fun y => β * Rf a b α β y) - (fun u : ℝ => b + β * u) * R1f a b α β) /
      (Rf a b α β) ^ 2 := by funext x; rfl
  rw [e]; refine this.congr_deriv ?_
  unfold c2f; simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]; ring

lemma line_d1 (g g1 h h1 : ℝ → ℂ) (a b α β : ℝ)
    (hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r) (hh : ∀ c, HasDerivAt h (h1 c) c) (u : ℝ)
    (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) :
    HasDerivAt (fun u => g (Rf a b α β u) * h (cf a b α β u))
      ((R1f a b α β u : ℂ) * g1 (Rf a b α β u) * h (cf a b α β u) +
        g (Rf a b α β u) * ((c1f a b α β u : ℂ) * h1 (cf a b α β u))) u := by
  have hG := (hg _ (Rf_pos a b α β u hu)).scomp u (hasDerivAt_Rf a b α β u hu)
  have hH := (hh (cf a b α β u)).scomp u (hasDerivAt_cf a b α β u hu)
  refine (hG.mul hH).congr_deriv ?_
  simp only [Complex.real_smul, Function.comp]

lemma line_d2 (g g1 g2 h h1 h2 : ℝ → ℂ) (a b α β : ℝ)
    (hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r) (hg1 : ∀ r, 0 < r → HasDerivAt g1 (g2 r) r)
    (hh : ∀ c, HasDerivAt h (h1 c) c) (hh1 : ∀ c, HasDerivAt h1 (h2 c) c) (u : ℝ)
    (hu : 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2) :
    HasDerivAt (fun u => (R1f a b α β u : ℂ) * g1 (Rf a b α β u) * h (cf a b α β u) +
        g (Rf a b α β u) * ((c1f a b α β u : ℂ) * h1 (cf a b α β u)))
      ((R2f a b α β u : ℂ) * g1 (Rf a b α β u) * h (cf a b α β u) +
        (R1f a b α β u : ℂ) ^ 2 * g2 (Rf a b α β u) * h (cf a b α β u) +
        2 * (R1f a b α β u : ℂ) * g1 (Rf a b α β u) * ((c1f a b α β u : ℂ) * h1 (cf a b α β u)) +
        g (Rf a b α β u) * ((c2f a b α β u : ℂ) * h1 (cf a b α β u) +
          (c1f a b α β u : ℂ) ^ 2 * h2 (cf a b α β u))) u := by
  have hRp := Rf_pos a b α β u hu
  have hR := hasDerivAt_Rf a b α β u hu
  have hc := hasDerivAt_cf a b α β u hu
  have hG := (hg _ hRp).scomp u hR
  have hG1 := (hg1 _ hRp).scomp u hR
  have hH := (hh (cf a b α β u)).scomp u hc
  have hH1 := (hh1 (cf a b α β u)).scomp u hc
  have hR1c := (hasDerivAt_R1f a b α β u hu).ofReal_comp
  have hc1c := (hasDerivAt_c1f a b α β u hu).ofReal_comp
  refine (((hR1c.mul hG1).mul hH).add (hG.mul (hc1c.mul hH1))).congr_deriv ?_
  simp only [Complex.real_smul, Function.comp, Pi.mul_apply]; ring

lemma line_dd (g g1 g2 h h1 h2 : ℝ → ℂ) (a b α β : ℝ) (hab : 0 < a ^ 2 + b ^ 2)
    (hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r) (hg1 : ∀ r, 0 < r → HasDerivAt g1 (g2 r) r)
    (hh : ∀ c, HasDerivAt h (h1 c) c) (hh1 : ∀ c, HasDerivAt h1 (h2 c) c) :
    deriv (deriv (fun u => g (Rf a b α β u) * h (cf a b α β u))) 0 =
      (R2f a b α β 0 : ℂ) * g1 (Rf a b α β 0) * h (cf a b α β 0) +
        (R1f a b α β 0 : ℂ) ^ 2 * g2 (Rf a b α β 0) * h (cf a b α β 0) +
        2 * (R1f a b α β 0 : ℂ) * g1 (Rf a b α β 0) * ((c1f a b α β 0 : ℂ) * h1 (cf a b α β 0)) +
        g (Rf a b α β 0) * ((c2f a b α β 0 : ℂ) * h1 (cf a b α β 0) +
          (c1f a b α β 0 : ℂ) ^ 2 * h2 (cf a b α β 0)) := by
  have hP : Continuous fun u : ℝ => (a + α * u) ^ 2 + (b + β * u) ^ 2 := by fun_prop
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (a + α * u) ^ 2 + (b + β * u) ^ 2 :=
    hP.continuousAt.eventually (lt_mem_nhds (by simpa using hab))
  have heq : deriv (fun u => g (Rf a b α β u) * h (cf a b α β u)) =ᶠ[𝓝 0]
      fun u => (R1f a b α β u : ℂ) * g1 (Rf a b α β u) * h (cf a b α β u) +
        g (Rf a b α β u) * ((c1f a b α β u : ℂ) * h1 (cf a b α β u)) :=
    hev.mono fun u hu => (line_d1 g g1 h h1 a b α β hg hh u hu).deriv
  rw [heq.deriv_eq]
  exact (line_d2 g g1 g2 h h1 h2 a b α β hg hg1 hh hh1 0 (by simpa using hab)).deriv

lemma lap_sum (g g1 g2 h h1 h2 : ℝ → ℂ) (a b : ℝ) (hab : 0 < a ^ 2 + b ^ 2) :
    let ρ := Real.sqrt (a ^ 2 + b ^ 2)
    let c := b / ρ
    ((R2f a b 1 0 0 : ℂ) * g1 (Rf a b 1 0 0) * h (cf a b 1 0 0) +
        (R1f a b 1 0 0 : ℂ) ^ 2 * g2 (Rf a b 1 0 0) * h (cf a b 1 0 0) +
        2 * (R1f a b 1 0 0 : ℂ) * g1 (Rf a b 1 0 0) * ((c1f a b 1 0 0 : ℂ) * h1 (cf a b 1 0 0)) +
        g (Rf a b 1 0 0) * ((c2f a b 1 0 0 : ℂ) * h1 (cf a b 1 0 0) +
          (c1f a b 1 0 0 : ℂ) ^ 2 * h2 (cf a b 1 0 0))) +
      ((R2f a b 0 1 0 : ℂ) * g1 (Rf a b 0 1 0) * h (cf a b 0 1 0) +
        (R1f a b 0 1 0 : ℂ) ^ 2 * g2 (Rf a b 0 1 0) * h (cf a b 0 1 0) +
        2 * (R1f a b 0 1 0 : ℂ) * g1 (Rf a b 0 1 0) * ((c1f a b 0 1 0 : ℂ) * h1 (cf a b 0 1 0)) +
        g (Rf a b 0 1 0) * ((c2f a b 0 1 0 : ℂ) * h1 (cf a b 0 1 0) +
          (c1f a b 0 1 0 : ℂ) ^ 2 * h2 (cf a b 0 1 0))) =
      (g2 ρ + g1 ρ / ρ) * h c + g ρ * (h2 c * (1 - c ^ 2) - c * h1 c) / ρ ^ 2 := by
  intro ρ c
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hab
  have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  have e1 : Rf a b 1 0 0 = ρ := by simp [Rf, ρ]
  have e2 : Rf a b 0 1 0 = ρ := by simp [Rf, ρ]
  have f1 : cf a b 1 0 0 = c := by simp [cf, e1, c]
  have f2 : cf a b 0 1 0 = c := by simp [cf, e2, c]
  have r1 : R1f a b 1 0 0 = a / ρ := by simp [R1f, e1]
  have r2 : R1f a b 0 1 0 = b / ρ := by simp [R1f, e2]
  have q1 : c1f a b 1 0 0 = -(b * (a / ρ)) / ρ ^ 2 := by simp [c1f, e1, r1]
  have q2 : c1f a b 0 1 0 = (ρ - b * (b / ρ)) / ρ ^ 2 := by simp [c1f, e2, r2]
  have s1 : R2f a b 1 0 0 = (ρ - a * (a / ρ)) / ρ ^ 2 := by simp [R2f, e1, r1]
  have s2 : R2f a b 0 1 0 = (ρ - b * (b / ρ)) / ρ ^ 2 := by simp [R2f, e2, r2]
  have t1 : c2f a b 1 0 0 = (-(b * ((ρ - a * (a / ρ)) / ρ ^ 2)) * ρ ^ 2 -
      (-(b * (a / ρ))) * (2 * ρ * (a / ρ))) / (ρ ^ 2) ^ 2 := by simp [c2f, e1, r1, s1]
  have t2 : c2f a b 0 1 0 = (-(b * ((ρ - b * (b / ρ)) / ρ ^ 2)) * ρ ^ 2 -
      (ρ - b * (b / ρ)) * (2 * ρ * (b / ρ))) / (ρ ^ 2) ^ 2 := by simp [c2f, e2, r2, s2]
  rw [e1, e2, f1, f2, r1, r2, q1, q2, s1, s2, t1, t2]
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρ2c : (ρ : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by exact_mod_cast hρ2
  simp only [c]
  push_cast
  field_simp
  linear_combination (-(b : ℂ) ^ 2 * g ρ * h2 (b / ρ) - 3 * (b : ℂ) * g ρ * h1 (b / ρ) * ρ +
    2 * (b : ℂ) * g1 ρ * h1 (b / ρ) * ρ ^ 2 + g1 ρ * h (b / ρ) * ρ ^ 3 -
    g2 ρ * h (b / ρ) * ρ ^ 4) * hρ2c


lemma hasDerivAt_S (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))
      (((t : ℂ) - Complex.I) / (((Real.sqrt t : ℝ) : ℂ) * (((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) t := by
  have hsq := (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  have hslit : ((t : ℂ) - 2 * Complex.I) ∈ Complex.slitPlane := Or.inr (by simp)
  have hw : HasDerivAt (fun w : ℂ => w - 2 * Complex.I) 1 (t : ℂ) := (hasDerivAt_id _).sub_const _
  have hs0 := ((hw.cpow_const (c := (1 / 2 : ℂ)) hslit)).comp_ofReal (z := t)
  have hne : ((t : ℂ) - 2 * Complex.I) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hs0ne : ((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hsqpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqc : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqpos.ne'
  have hsq2 : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  have hs02 : (((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)) ^ 2 = (t : ℂ) - 2 * Complex.I := by
    rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
  have hsub : ((t : ℂ) - 2 * Complex.I) ^ ((1 / 2 : ℂ) - 1) =
      ((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) / ((t : ℂ) - 2 * Complex.I) := by
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  refine (hsq.mul hs0).congr_deriv ?_
  simp only [mul_one]
  rw [hsub]
  set q := ((Real.sqrt t : ℝ) : ℂ)
  set p := ((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)
  push_cast
  field_simp
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hsqc
  linear_combination p ^ 2 * ((t : ℂ) - 2 * Complex.I) * hqq +
    ((t : ℂ) - 2 * Complex.I + q ^ 2) * hs02 + ((t : ℂ) - 2 * Complex.I) * hsq2

noncomputable def Sf (t : ℝ) : ℂ :=
  ((Real.sqrt t : ℝ) : ℂ) * (((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)
noncomputable def c0f (t : ℝ) : ℂ := -(1 / ((Real.pi : ℂ) * Sf t))
noncomputable def tauf (t : ℝ) : ℂ := 1 + Complex.I * (t : ℂ)
noncomputable def gfun (k t r : ℝ) : ℂ := c0f t * Complex.exp (Complex.I * k * r * tauf t)
noncomputable def g1fun (k t r : ℝ) : ℂ :=
  c0f t * (Complex.I * k * tauf t) * Complex.exp (Complex.I * k * r * tauf t)
noncomputable def g2fun (k t r : ℝ) : ℂ :=
  c0f t * (Complex.I * k * tauf t) ^ 2 * Complex.exp (Complex.I * k * r * tauf t)
noncomputable def hfun (t c : ℝ) : ℂ := (1 + tauf t * c) / (tauf t + c) ^ 2
noncomputable def h1fun (t c : ℝ) : ℂ := (tauf t ^ 2 - tauf t * c - 2) / (tauf t + c) ^ 3
noncomputable def h2fun (t c : ℝ) : ℂ := (-4 * tauf t ^ 2 + 2 * tauf t * c + 6) / (tauf t + c) ^ 4

lemma Sf_ne (t : ℝ) (ht : 0 < t) : Sf t ≠ 0 := by
  have hslit : ((t : ℂ) - 2 * Complex.I) ∈ Complex.slitPlane := Or.inr (by simp)
  have hne : ((t : ℂ) - 2 * Complex.I) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hs0ne : ((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hsqc : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  exact mul_ne_zero hsqc hs0ne

lemma Sf_sq (t : ℝ) (ht : 0 < t) : Sf t ^ 2 = (t : ℂ) * ((t : ℂ) - 2 * Complex.I) := by
  have hsq2 : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  have hs02 : (((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)) ^ 2 = (t : ℂ) - 2 * Complex.I := by
    rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
  rw [Sf, mul_pow, hsq2, hs02]

lemma tau_add_ne (t : ℝ) (ht : 0 < t) (c : ℝ) : tauf t + c ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp [tauf] at this; linarith

set_option maxRecDepth 20000 in
set_option pp.deepTerms true in
set_option pp.maxSteps 10000000 in
set_option maxHeartbeats 4000000 in
lemma Q_deriv (k ρ b t : ℝ) (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((ρ : ℂ) + (b : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 3))))
      ((g2fun k t ρ + g1fun k t ρ / ρ) * hfun t (b / ρ) +
        gfun k t ρ * (h2fun t (b / ρ) * (1 - ((b / ρ : ℝ) : ℂ) ^ 2) - ((b / ρ : ℝ) : ℂ) * h1fun t (b / ρ)) /
          (ρ : ℂ) ^ 2 + (k : ℂ) ^ 2 * (gfun k t ρ * hfun t (b / ρ))) t := by
  have hS := hasDerivAt_S t ht
  have hT : HasDerivAt (fun s : ℝ => 1 + Complex.I * ((s : ℝ) : ℂ)) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_add 1
  have hE : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((s : ℝ) : ℂ))))
      (Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((t : ℝ) : ℂ))) * (Complex.I * k * ρ * Complex.I)) t :=
    (hT.const_mul (Complex.I * k * ρ)).cexp
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hD : ∀ s : ℝ, 0 < s → (ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ) ≠ 0 := by
    intro s hs h; have := congrArg Complex.im h; simp at this
    rcases this with h1 | h1 <;> linarith
  have hDd : HasDerivAt (fun s : ℝ => (ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ))
      ((ρ : ℂ) * Complex.I) t := (hT.const_mul _).add_const _
  have hN1 : HasDerivAt (fun s : ℝ => Complex.I * k * ((ρ : ℂ) + (b : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))))
      (Complex.I * k * ((b : ℂ) * Complex.I)) t := ((hT.const_mul (b : ℂ)).const_add (ρ : ℂ)).const_mul _
  have hN2 : HasDerivAt (fun s : ℝ => (1 + Complex.I * ((s : ℝ) : ℂ)) * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2)
      (Complex.I * (b : ℂ) * ρ) t := by
    have := ((hT.mul_const (b : ℂ)).mul_const (ρ : ℂ)).add_const (2 * (ρ : ℂ) ^ 2) |>.sub_const ((b : ℂ) ^ 2)
    exact this
  have hB := (hN1.div (hDd.pow 2) (pow_ne_zero 2 (hD t ht))).add
    (hN2.div ((hDd.pow 3).const_mul (ρ : ℂ)) (mul_ne_zero hρc (pow_ne_zero 3 (hD t ht))))
  have hQ := ((hE.const_mul (Complex.I / Real.pi)).mul hS.neg).mul hB
  refine hQ.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.sub_apply]
  have hSne := Sf_ne t ht
  have hS2 := Sf_sq t ht
  have hτ := tau_add_ne t ht (b / ρ)
  unfold gfun g1fun g2fun hfun h1fun h2fun c0f tauf
  unfold tauf at hτ
  rw [show ((Real.sqrt t : ℝ) : ℂ) * (((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) = Sf t from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hDt := hD t ht
  set S := Sf t
  set E := Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((t : ℝ) : ℂ)))
  push_cast at hτ ⊢
  field_simp
  linear_combination (-E*Complex.I^7*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^3 - 2*E*Complex.I^6*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ)^2 - 3*E*Complex.I^6*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^2 - E*Complex.I^6*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ)^2 - E*Complex.I^5*(b:ℂ)^3*(k:ℂ)^2*(ρ:ℂ)^2*(t:ℂ) - 4*E*Complex.I^5*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ) - 5*E*Complex.I^5*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ) - 2*E*Complex.I^5*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ) - E*Complex.I^4*(b:ℂ)^3*(k:ℂ)^2*(ρ:ℂ)^2 - 3*E*Complex.I^4*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3 - 3*E*Complex.I^4*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4 - E*Complex.I^4*(k:ℂ)^2*(ρ:ℂ)^5 + 2*E*Complex.I^3*(b:ℂ)*(ρ:ℂ)^2*(t:ℂ) - 4*E*Complex.I^2*(b:ℂ)^2*(ρ:ℂ) + 2*E*Complex.I^2*(b:ℂ)*(ρ:ℂ)^2 + 6*E*Complex.I^2*(ρ:ℂ)^3) * hS2 + (2*E*Complex.I^6*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^4 + 4*E*Complex.I^5*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ)^3 + 6*E*Complex.I^5*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^3 + 2*E*Complex.I^5*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ)^3 + 2*E*Complex.I^4*(b:ℂ)^3*(k:ℂ)^2*(ρ:ℂ)^2*(t:ℂ)^2 + 8*E*Complex.I^4*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ)^2 + 10*E*Complex.I^4*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^2 + E*Complex.I^4*(b:ℂ)*(k:ℂ)*(ρ:ℂ)^3*(t:ℂ)^3 + 4*E*Complex.I^4*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ)^2 + 2*E*Complex.I^3*(b:ℂ)^3*(k:ℂ)^2*(ρ:ℂ)^2*(t:ℂ) + 6*E*Complex.I^3*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ) + 2*E*Complex.I^3*(b:ℂ)^2*(k:ℂ)*(ρ:ℂ)^2*(t:ℂ)^2 + E*Complex.I^3*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^3 + 6*E*Complex.I^3*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ) + 3*E*Complex.I^3*(b:ℂ)*(k:ℂ)*(ρ:ℂ)^3*(t:ℂ)^2 + 2*E*Complex.I^3*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ) + E*Complex.I^3*(k:ℂ)*(ρ:ℂ)^4*(t:ℂ)^2 + E*Complex.I^2*(b:ℂ)^3*(k:ℂ)*(ρ:ℂ)*(t:ℂ) + 2*E*Complex.I^2*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ)^2 + 4*E*Complex.I^2*(b:ℂ)^2*(k:ℂ)*(ρ:ℂ)^2*(t:ℂ) + 3*E*Complex.I^2*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ)^2 + 5*E*Complex.I^2*(b:ℂ)*(k:ℂ)*(ρ:ℂ)^3*(t:ℂ) - 3*E*Complex.I^2*(b:ℂ)*(ρ:ℂ)^2*(t:ℂ)^2 + E*Complex.I^2*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ)^2 + 2*E*Complex.I^2*(k:ℂ)*(ρ:ℂ)^4*(t:ℂ) + E*Complex.I*(b:ℂ)^3*(k:ℂ)^2*(ρ:ℂ)^2*(t:ℂ) + E*Complex.I*(b:ℂ)^3*(k:ℂ)*(ρ:ℂ) + 4*E*Complex.I*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3*(t:ℂ) + 3*E*Complex.I*(b:ℂ)^2*(k:ℂ)*(ρ:ℂ)^2 + 8*E*Complex.I*(b:ℂ)^2*(ρ:ℂ)*(t:ℂ) + 5*E*Complex.I*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4*(t:ℂ) + 3*E*Complex.I*(b:ℂ)*(k:ℂ)*(ρ:ℂ)^3 - 2*E*Complex.I*(b:ℂ)*(ρ:ℂ)^2*(t:ℂ) + 2*E*Complex.I*(k:ℂ)^2*(ρ:ℂ)^5*(t:ℂ) + E*Complex.I*(k:ℂ)*(ρ:ℂ)^4 - 10*E*Complex.I*(ρ:ℂ)^3*(t:ℂ) + E*(b:ℂ)^3*(k:ℂ)^2*(ρ:ℂ)^2 - E*(b:ℂ)^3 + 3*E*(b:ℂ)^2*(k:ℂ)^2*(ρ:ℂ)^3 + 3*E*(b:ℂ)*(k:ℂ)^2*(ρ:ℂ)^4 + 3*E*(b:ℂ)*(ρ:ℂ)^2 + E*(k:ℂ)^2*(ρ:ℂ)^5 + 2*E*(ρ:ℂ)^3) * Complex.I_sq


lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]

lemma hasDerivAt_gfun (k t r : ℝ) : HasDerivAt (gfun k t) (g1fun k t r) r := by
  have h1 : HasDerivAt (fun r : ℝ => Complex.I * k * (r : ℂ) * tauf t) (Complex.I * k * tauf t) r := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * k)).mul_const (tauf t)
    simpa using this
  have := (h1.cexp).const_mul (c0f t)
  unfold gfun g1fun; exact this.congr_deriv (by ring)

lemma hasDerivAt_g1fun (k t r : ℝ) : HasDerivAt (g1fun k t) (g2fun k t r) r := by
  have h1 : HasDerivAt (fun r : ℝ => Complex.I * k * (r : ℂ) * tauf t) (Complex.I * k * tauf t) r := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * k)).mul_const (tauf t)
    simpa using this
  have := (h1.cexp).const_mul (c0f t * (Complex.I * k * tauf t))
  unfold g1fun g2fun; exact this.congr_deriv (by ring)

lemma hasDerivAt_hfun (t : ℝ) (ht : 0 < t) (c : ℝ) : HasDerivAt (hfun t) (h1fun t c) c := by
  have hc : HasDerivAt (fun c : ℝ => (c : ℂ)) 1 c := Complex.ofRealCLM.hasDerivAt
  have hN := (hc.const_mul (tauf t)).const_add 1
  have hD := (hc.const_add (tauf t)).pow 2
  have hne := tau_add_ne t ht c
  have := hN.div hD (pow_ne_zero 2 hne)
  unfold hfun h1fun
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma hasDerivAt_h1fun (t : ℝ) (ht : 0 < t) (c : ℝ) : HasDerivAt (h1fun t) (h2fun t c) c := by
  have hc : HasDerivAt (fun c : ℝ => (c : ℂ)) 1 c := Complex.ofRealCLM.hasDerivAt
  have hN := ((hc.const_mul (tauf t)).const_sub (tauf t ^ 2)).sub_const 2
  have hD := (hc.const_add (tauf t)).pow 3
  have hne := tau_add_ne t ht c
  have := hN.div hD (pow_ne_zero 3 hne)
  unfold h1fun h2fun
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma F_eq (k t ρ b : ℝ) (hρ : 0 < ρ) (ht : 0 < t) :
    (((ρ : ℂ) * Complex.exp (Complex.I * k * ρ) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ρ * (t)) : ℝ) : ℂ) *
          ((ρ : ℂ) + ((1 : ℝ) : ℂ) * b * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((ρ : ℂ) * (t : ℝ) - Complex.I * (ρ + ((1 : ℝ) : ℂ) * b)) ^ 2))) = gfun k t ρ * hfun t (b / ρ) := by
  have hne : ((t : ℂ) - 2 * Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hs0ne : ((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqc : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hD : (ρ : ℂ) * (t : ℂ) - Complex.I * (ρ + b) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    rcases this with h1 | h1 <;> linarith
  have hD2 : (ρ : ℂ) * (1 + Complex.I * t) + b ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
    rcases this with h1 | h1 <;> linarith
  have hτ := tau_add_ne t ht (b / ρ)
  have hrp : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hexp : Complex.exp (Complex.I * k * ρ) * Complex.exp ((-k * ρ * t : ℝ) : ℂ) =
      Complex.exp (Complex.I * k * ρ * tauf t) := by
    rw [← Complex.exp_add]; congr 1; unfold tauf; push_cast; ring_nf; rw [Complex.I_sq]; ring
  unfold gfun hfun c0f Sf
  rw [hrp]
  push_cast
  rw [← Complex.ofReal_exp] at *
  push_cast at hexp hτ ⊢
  rw [← hexp]
  unfold tauf at hτ ⊢
  have e1 : (1 + Complex.I * (t : ℂ) + (b : ℂ) / ρ) = ((ρ : ℂ) * (1 + Complex.I * t) + b) / ρ := by
    field_simp
  rw [e1]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  field_simp
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring_nf

lemma norm_R2 (v : R2) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]

lemma lapG (k t : ℝ) (ht : 0 < t) (r x : R2) (hb : 0 < (x - r) 1) :
    Laplacian.laplacian (fun x' : R2 => gfun k t ‖x' - r‖ * hfun t ((x' - r) 1 / ‖x' - r‖)) x =
      (g2fun k t ‖x - r‖ + g1fun k t ‖x - r‖ / ‖x - r‖) * hfun t ((x - r) 1 / ‖x - r‖) +
        gfun k t ‖x - r‖ * (h2fun t ((x - r) 1 / ‖x - r‖) * (1 - (((x - r) 1 / ‖x - r‖ : ℝ) : ℂ) ^ 2) -
          (((x - r) 1 / ‖x - r‖ : ℝ) : ℂ) * h1fun t ((x - r) 1 / ‖x - r‖)) / (‖x - r‖ : ℂ) ^ 2 := by
  set a := (x - r) 0 with ha
  set b := (x - r) 1 with hbdef
  have hz0 : x - r ≠ 0 := fun h => by rw [hbdef, h] at hb; simp at hb
  have hab : 0 < a ^ 2 + b ^ 2 := by positivity
  have hρ : ‖x - r‖ = Real.sqrt (a ^ 2 + b ^ 2) := norm_R2 _
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - r‖) x :=
    (contDiffAt_norm ℝ hz0).comp x (contDiffAt_id.sub contDiffAt_const)
  have hnne : ‖x - r‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hgc : ContDiff ℝ 2 (gfun k t) := by
    unfold gfun
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const))
  have hhc : ContDiff ℝ 2 (hfun t) := by
    have e : hfun t = fun c : ℝ => (1 + tauf t * (c : ℂ)) * ((tauf t + (c : ℂ)) ^ 2)⁻¹ := by
      funext c; unfold hfun; rw [div_eq_mul_inv]
    rw [e]
    exact (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
      (((contDiff_const.add Complex.ofRealCLM.contDiff).pow 2).inv
        fun c => pow_ne_zero 2 (tau_add_ne t ht c))
  have hcoord : ContDiffAt ℝ 2 (fun x' : R2 => (x' - r) 1) x := by
    have : (fun x' : R2 => (x' - r) 1) = fun x' => (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (x' - r) := by
      funext x'; simp
    rw [this]
    exact (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)
  have hGc : ContDiffAt ℝ 2 (fun x' : R2 => gfun k t ‖x' - r‖ * hfun t ((x' - r) 1 / ‖x' - r‖)) x :=
    (hgc.contDiffAt.comp x hn).mul (hhc.contDiffAt.comp x (hcoord.div hn hnne))
  rw [lap_eq, second_line _ _ _ hGc, second_line _ _ _ hGc]
  have e0 : (fun u : ℝ => gfun k t ‖x + u • pt 1 0 - r‖ * hfun t ((x + u • pt 1 0 - r) 1 / ‖x + u • pt 1 0 - r‖)) =
      fun u => gfun k t (Rf a b 1 0 u) * hfun t (cf a b 1 0 u) := by
    funext u
    have h0 : (x + u • pt 1 0 - r) 0 = a + 1 * u := by simp [ha, pt]; ring
    have h1 : (x + u • pt 1 0 - r) 1 = b + 0 * u := by simp [hbdef, pt]
    rw [norm_R2, h0, h1]; rfl
  have e1 : (fun u : ℝ => gfun k t ‖x + u • pt 0 1 - r‖ * hfun t ((x + u • pt 0 1 - r) 1 / ‖x + u • pt 0 1 - r‖)) =
      fun u => gfun k t (Rf a b 0 1 u) * hfun t (cf a b 0 1 u) := by
    funext u
    have h0 : (x + u • pt 0 1 - r) 0 = a + 0 * u := by simp [ha, pt]
    have h1 : (x + u • pt 0 1 - r) 1 = b + 1 * u := by simp [hbdef, pt]; ring
    rw [norm_R2, h0, h1]; rfl
  simp only [] at e0 e1 ⊢
  rw [e0, e1]
  have hg := fun r (_ : 0 < r) => hasDerivAt_gfun k t r
  have hg1 := fun r (_ : 0 < r) => hasDerivAt_g1fun k t r
  have hh := hasDerivAt_hfun t ht
  have hh1 := hasDerivAt_h1fun t ht
  rw [line_dd _ _ _ _ _ _ a b 1 0 hab hg hg1 hh hh1, line_dd _ _ _ _ _ _ a b 0 1 hab hg hg1 hh hh1]
  rw [lap_sum _ _ _ _ _ _ a b hab, hρ]

end PHI

theorem solution (k : ℝ) (hk : 0 < k) (r x : R2) (hx : r 1 < x 1)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖x - r‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖x - r‖ : ℂ) + ((x - r) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖x - r‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((x - r) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((x - r) 1 : ℂ) * ‖x - r‖ + 2 * (‖x - r‖ : ℂ) ^ 2 - ((x - r) 1 : ℂ) ^ 2) /
            ((‖x - r‖ : ℂ) * ((‖x - r‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((x - r) 1 : ℂ)) ^ 3))))
      (Laplacian.laplacian ((fun x' : R2 => (((‖x' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x' - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x' - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x' - r‖ + ((1 : ℝ) : ℂ) * (x' - r) 1)) ^ 2)))) : R2 → ℂ) x +
      (k : ℂ) ^ 2 * (((‖x - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖x - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖x - r‖ * (t)) : ℝ) : ℂ) *
          ((‖x - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (x - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖x - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖x - r‖ + ((1 : ℝ) : ℂ) * (x - r) 1)) ^ 2)))) t := by
  have hb : 0 < (x - r) 1 := by simp; linarith
  have hz0 : x - r ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hzn : 0 < ‖x - r‖ := norm_pos_iff.mpr hz0
  have hcont : Continuous fun x' : R2 => ‖x' - r‖ := by fun_prop
  have hev : ∀ᶠ x' in 𝓝 x, 0 < ‖x' - r‖ := hcont.continuousAt.eventually (lt_mem_nhds hzn)
  have hcongr := hev.mono fun x' hx' => PHI.F_eq k t ‖x' - r‖ ((x' - r) 1) hx' ht
  rw [(laplacian_congr_nhds hcongr).eq_of_nhds, PHI.F_eq k t ‖x - r‖ ((x - r) 1) hzn ht,
    PHI.lapG k t ht r x hb]
  exact PHI.Q_deriv k ‖x - r‖ ((x - r) 1) t hzn ht
