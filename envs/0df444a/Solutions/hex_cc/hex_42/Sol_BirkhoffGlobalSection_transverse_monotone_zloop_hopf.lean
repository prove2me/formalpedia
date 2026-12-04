-- Prove2me | solution 1 for BirkhoffGlobalSection.transverse_monotone_zloop_hopf
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-04T18:09:31.807638+00:00
-- url     : https://prove2.me/submissions/3d7d9052-ca24-4fec-b112-f472f29a7591

import Definitions.hex_9e.hex_fb.Def_BirkhoffGlobalSection_TransverseHopf
import Mathlib


open BirkhoffGlobalSection Set
open scoped ContDiff

namespace RegMT

noncomputable section

/-- The radial contact form in `(z, w)` coordinates. -/
lemma contact_eq (y v : Phase) :
    phaseRadialContact y v = (y 2 * v 0 + y 3 * v 1 - y 0 * v 2 - y 1 * v 3) / 2 := by
  simp [phaseRadialContact, phaseSymplecticForm]; ring

section Curve

variable (γ : ℝ → Phase) (P : ℝ) (ρ θ : ℝ → ℝ)

/-- The angle used at stage parameter `p1`. -/
def psi (p1 t : ℝ) : ℝ := (1 - p1) * (Real.pi * t / P) + p1 * θ t

/-- The interpolating family. Its `z`-part is `R e^{iψ}`; its `w`-part interpolates between
`Q · i e^{iψ}` and the `w`-part of `γ`. -/
def Cf (p1 p2 p3 p4 t : ℝ) : Phase :=
  let ψ := psi P θ p1 t
  let Q := (1 - p2) + p2 * ρ t
  let R := (1 - p3) + p3 * ρ t
  ![R * Real.cos ψ, R * Real.sin ψ,
    (1 - p4) * Q * -Real.sin ψ + p4 * γ t 2, (1 - p4) * Q * Real.cos ψ + p4 * γ t 3]

/-- The velocity of the family, in terms of the derivatives of its ingredients. -/
def Vf (p1 p2 p3 p4 t ψ' Q' R' : ℝ) (W' : Phase) : Phase :=
  let ψ := psi P θ p1 t
  let Q := (1 - p2) + p2 * ρ t
  let R := (1 - p3) + p3 * ρ t
  ![R' * Real.cos ψ - R * ψ' * Real.sin ψ,
    R' * Real.sin ψ + R * ψ' * Real.cos ψ,
    (1 - p4) * (Q' * -Real.sin ψ - Q * ψ' * Real.cos ψ) + p4 * W' 2,
    (1 - p4) * (Q' * Real.cos ψ - Q * ψ' * Real.sin ψ) + p4 * W' 3]

end Curve

section Props

variable {γ : ℝ → Phase} {P : ℝ} {ρ θ : ℝ → ℝ}

lemma Cf_one (hpolar : ∀ t, γ t 0 = ρ t * Real.cos (θ t) ∧ γ t 1 = ρ t * Real.sin (θ t))
    (t : ℝ) : Cf γ P ρ θ 1 1 1 1 t = γ t := by
  ext i; fin_cases i <;> simp [Cf, psi, (hpolar t).1, (hpolar t).2]

/-- The transversality identity: `λ(C, C') = (1-p₄) R Q ψ' + p₄ (W·z' - z·W')/2`. -/
lemma Cf_contact (p1 p2 p3 p4 t ψ' Q' R' : ℝ) (W' : Phase) :
    phaseRadialContact (Cf γ P ρ θ p1 p2 p3 p4 t) (Vf P ρ θ p1 p2 p3 p4 t ψ' Q' R' W') =
      (1 - p4) * (((1 - p3) + p3 * ρ t) * ((1 - p2) + p2 * ρ t) * ψ') +
        p4 * ((γ t 2 * Vf P ρ θ p1 p2 p3 p4 t ψ' Q' R' W' 0 +
          γ t 3 * Vf P ρ θ p1 p2 p3 p4 t ψ' Q' R' W' 1 -
          Cf γ P ρ θ p1 p2 p3 p4 t 0 * W' 2 - Cf γ P ρ θ p1 p2 p3 p4 t 1 * W' 3) / 2) := by
  rw [contact_eq]
  simp only [Cf, Vf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  have h := Real.sin_sq_add_cos_sq (psi P θ p1 t)
  linear_combination ((1 - p4) * ((1 - p3) + p3 * ρ t) * ((1 - p2) + p2 * ρ t) * ψ') * h

end Props

section Deriv

variable {γ : ℝ → Phase} {P : ℝ} {ρ θ : ℝ → ℝ}

lemma psi_hasDerivAt {p1 t θ' : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (psi P θ p1) ((1 - p1) * (Real.pi / P) + p1 * θ') t := by
  unfold psi
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / P) (Real.pi / P) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const P
  exact ((h1.const_mul (1 - p1)).add (hθ.const_mul p1)).congr_deriv (by ring)

lemma Cf_hasDerivAt {p1 p2 p3 p4 t θ' ρ' : ℝ} {W' : Phase}
    (hγ : HasDerivAt γ W' t) (hρ : HasDerivAt ρ ρ' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (Cf γ P ρ θ p1 p2 p3 p4)
      (Vf P ρ θ p1 p2 p3 p4 t ((1 - p1) * (Real.pi / P) + p1 * θ') (p2 * ρ') (p3 * ρ') W') t := by
  have hψ := psi_hasDerivAt (P := P) (p1 := p1) hθ
  have hQ : HasDerivAt (fun t => (1 - p2) + p2 * ρ t) (p2 * ρ') t :=
    (hρ.const_mul p2).const_add _
  have hR : HasDerivAt (fun t => (1 - p3) + p3 * ρ t) (p3 * ρ') t :=
    (hρ.const_mul p3).const_add _
  have hc := hψ.cos
  have hs := hψ.sin
  have hγ2 : HasDerivAt (fun t => γ t 2) (W' 2) t := hasDerivAt_pi.1 hγ 2
  have hγ3 : HasDerivAt (fun t => γ t 3) (W' 3) t := hasDerivAt_pi.1 hγ 3
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hR.mul hc).congr_deriv (by simp [Vf]; ring)
  · exact (hR.mul hs).congr_deriv (by simp [Vf]; ring)
  · exact ((((hQ.const_mul (1 - p4)).mul hs.neg)).add (hγ2.const_mul p4)).congr_deriv
      (by simp [Vf]; ring)
  · exact ((((hQ.const_mul (1 - p4)).mul hc)).add (hγ3.const_mul p4)).congr_deriv
      (by simp [Vf]; ring)

/-- Positivity of the contact form along every member of the scheduled family. -/
lemma contact_pos (hP : 0 < P) {p1 p2 p3 p4 t θ' ρ' : ℝ} {W' : Phase}
    (hγ : HasDerivAt γ W' t) (hρd : HasDerivAt ρ ρ' t) (hθd : HasDerivAt θ θ' t)
    (hpolar : ∀ t, γ t 0 = ρ t * Real.cos (θ t) ∧ γ t 1 = ρ t * Real.sin (θ t))
    (htrans : 0 < phaseRadialContact (γ t) W') (hρpos : 0 < ρ t) (hθmono : 0 < θ')
    (h1 : p1 ∈ Icc (0:ℝ) 1) (h2 : p2 ∈ Icc (0:ℝ) 1) (h3 : p3 ∈ Icc (0:ℝ) 1)
    (h4 : p4 ∈ Icc (0:ℝ) 1) (hsched : 0 < p4 → p1 = 1 ∧ p3 = 1) :
    0 < phaseRadialContact (Cf γ P ρ θ p1 p2 p3 p4 t)
      (Vf P ρ θ p1 p2 p3 p4 t ((1 - p1) * (Real.pi / P) + p1 * θ') (p2 * ρ') (p3 * ρ') W') := by
  rw [Cf_contact]
  have hQ : 0 < (1 - p2) + p2 * ρ t := by
    rcases eq_or_lt_of_le h2.2 with h | h
    · subst h; simpa using hρpos
    · nlinarith [h2.1]
  have hR : 0 < (1 - p3) + p3 * ρ t := by
    rcases eq_or_lt_of_le h3.2 with h | h
    · subst h; simpa using hρpos
    · nlinarith [h3.1]
  have hψ : 0 < (1 - p1) * (Real.pi / P) + p1 * θ' := by
    have : 0 < Real.pi / P := div_pos Real.pi_pos hP
    rcases eq_or_lt_of_le h1.2 with h | h
    · subst h; simpa using hθmono
    · nlinarith [h1.1]
  have hfirst : 0 ≤ (1 - p4) * (((1 - p3) + p3 * ρ t) * ((1 - p2) + p2 * ρ t) *
      ((1 - p1) * (Real.pi / P) + p1 * θ')) :=
    mul_nonneg (by linarith [h4.2]) (by positivity)
  rcases eq_or_lt_of_le h4.1 with h | h
  · subst h
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    positivity
  · obtain ⟨rfl, rfl⟩ := hsched h
    -- with `p₁ = p₃ = 1` the `z`-part is that of `γ`
    have hz0 : Cf γ P ρ θ 1 p2 1 p4 t 0 = γ t 0 := by simp [Cf, psi, (hpolar t).1]
    have hz1 : Cf γ P ρ θ 1 p2 1 p4 t 1 = γ t 1 := by simp [Cf, psi, (hpolar t).2]
    -- and its velocity is that of `γ`
    have hd0 : HasDerivAt (fun t => ρ t * Real.cos (θ t)) (W' 0) t := by
      have := hasDerivAt_pi.1 hγ 0
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hpolar s).1.symm)
    have hd1 : HasDerivAt (fun t => ρ t * Real.sin (θ t)) (W' 1) t := by
      have := hasDerivAt_pi.1 hγ 1
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hpolar s).2.symm)
    have e0 := (hρd.mul hθd.cos).unique hd0
    have e1 := (hρd.mul hθd.sin).unique hd1
    have hv0 : Vf P ρ θ 1 p2 1 p4 t ((1 - 1) * (Real.pi / P) + 1 * θ') (p2 * ρ') (1 * ρ') W' 0 =
        W' 0 := by simp [Vf, psi]; rw [← e0]; ring
    have hv1 : Vf P ρ θ 1 p2 1 p4 t ((1 - 1) * (Real.pi / P) + 1 * θ') (p2 * ρ') (1 * ρ') W' 1 =
        W' 1 := by simp [Vf, psi]; rw [← e1]; ring
    rw [hz0, hz1, hv0, hv1]
    rw [contact_eq] at htrans
    have : 0 < (γ t 2 * W' 0 + γ t 3 * W' 1 - γ t 0 * W' 2 - γ t 1 * W' 3) / 2 := htrans
    nlinarith

end Deriv

end

end RegMT


open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegMT

noncomputable section

local notation "sT" => Real.smoothTransition

/-! ### The time schedule -/

def aS (τ : ℝ) : ℝ := Real.pi / 4 * sT (9 * τ)
def q1 (τ : ℝ) : ℝ := sT (9 * τ - 2)
def q2 (τ : ℝ) : ℝ := sT (9 * τ - 4)
def q3 (τ : ℝ) : ℝ := sT (9 * τ - 6)
def q4 (τ : ℝ) : ℝ := sT (9 * τ - 8)

lemma sT_mem (x : ℝ) : sT x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

lemma sched {τ : ℝ} (h : 0 < q4 τ) : q1 τ = 1 ∧ q3 τ = 1 := by
  have hτ : 8 < 9 * τ := by
    by_contra hle; push Not at hle
    have := Real.smoothTransition.zero_of_nonpos (x := 9 * τ - 8) (by linarith)
    simp only [q4] at h; linarith
  exact ⟨Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)⟩

/-! ### The rotation stage -/

/-- Rotation of the standard Hopf circle into the fibre over the round `z`-circle, scaled by
`√2` so that it matches the family `Cf` exactly at the end of the rotation. -/
def Fs (P a t : ℝ) : Phase :=
  let ψ := Real.pi * t / P
  Real.sqrt 2 • ![Real.cos ψ * Real.cos a, Real.sin ψ * Real.sin a, -(Real.sin ψ * Real.cos a),
    Real.cos ψ * Real.sin a]

section Glue

variable (γ : ℝ → Phase) (P : ℝ) (ρ θ : ℝ → ℝ)

/-- The glued family of curves, parametrized by the schedule time `τ`. -/
def Big (τ t : ℝ) : Phase :=
  if τ < 1 / 6 then Fs P (aS τ) t else Cf γ P ρ θ (q1 τ) (q2 τ) (q3 τ) (q4 τ) t

variable {γ P ρ θ}

lemma Fs_quarter (t : ℝ) : Fs P (Real.pi / 4) t = Cf γ P ρ θ 0 0 0 0 t := by
  have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i; fin_cases i <;>
    simp [Fs, Cf, psi, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    (ring_nf; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring)

lemma Big_eq_Cf {τ : ℝ} (hτ : 1 / 9 < τ) (t : ℝ) :
    Big γ P ρ θ τ t = Cf γ P ρ θ (q1 τ) (q2 τ) (q3 τ) (q4 τ) t := by
  unfold Big
  split_ifs with h
  · have ha : aS τ = Real.pi / 4 := by
      simp only [aS]; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have z : ∀ k : ℝ, 2 ≤ k → sT (9 * τ - k) = 0 := fun k hk =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [ha, Fs_quarter, q1, q2, q3, q4, z 2 le_rfl, z 4 (by norm_num), z 6 (by norm_num),
      z 8 (by norm_num)]
  · rfl

lemma Big_eq_Fs {τ : ℝ} (hτ : τ < 1 / 6) (t : ℝ) : Big γ P ρ θ τ t = Fs P (aS τ) t := by
  unfold Big; rw [if_pos hτ]

lemma Fs_smooth : ContDiff ℝ ∞ fun q : ℝ × ℝ => Fs P (aS q.1) q.2 := by
  have hs : ContDiff ℝ ∞ sT := Real.smoothTransition.contDiff
  unfold Fs aS
  refine (contDiff_const (c := Real.sqrt 2)).smul (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma Cf_smooth (hγ : ContDiff ℝ ∞ γ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => Cf γ P ρ θ (q1 q.1) (q2 q.1) (q3 q.1) (q4 q.1) q.2 := by
  have hs : ContDiff ℝ ∞ sT := Real.smoothTransition.contDiff
  have h2 : ContDiff ℝ ∞ fun t => γ t 2 := contDiff_pi.1 hγ 2
  have h3 : ContDiff ℝ ∞ fun t => γ t 3 := contDiff_pi.1 hγ 3
  unfold Cf psi q1 q2 q3 q4
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma Big_smooth (hγ : ContDiff ℝ ∞ γ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => Big γ P ρ θ q.1 q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.1 < 1 / 6
  · have hev : (fun q : ℝ × ℝ => Big γ P ρ θ q.1 q.2) =ᶠ[𝓝 q]
        fun q => Fs P (aS q.1) q.2 := by
      have : {q : ℝ × ℝ | q.1 < 1 / 6} ∈ 𝓝 q :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hq
      filter_upwards [this] with q' hq' using Big_eq_Fs hq' _
    exact (Fs_smooth.contDiffAt).congr_of_eventuallyEq hev
  · have hev : (fun q : ℝ × ℝ => Big γ P ρ θ q.1 q.2) =ᶠ[𝓝 q]
        fun q => Cf γ P ρ θ (q1 q.1) (q2 q.1) (q3 q.1) (q4 q.1) q.2 := by
      have : {q : ℝ × ℝ | 1 / 9 < q.1} ∈ 𝓝 q :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds
          (by show (1:ℝ) / 9 < q.1; push Not at hq; linarith)
      filter_upwards [this] with q' hq' using Big_eq_Cf hq' _
    exact ((Cf_smooth hγ hρ hθ).contDiffAt).congr_of_eventuallyEq hev

/-- Antipodal half-period symmetry of the glued family. -/
lemma Big_anti (hP : 0 < P) (hanti : ∀ t, γ (t + P) = -γ t) (hρper : ∀ t, ρ (t + P) = ρ t)
    (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) (τ t : ℝ) :
    Big γ P ρ θ τ (t + P) = -Big γ P ρ θ τ t := by
  have hψ : Real.pi * (t + P) / P = Real.pi * t / P + Real.pi := by field_simp
  unfold Big
  split_ifs
  · ext i; fin_cases i <;> simp [Fs, hψ, Real.cos_add_pi, Real.sin_add_pi] <;> ring
  · have hp : ∀ p1, psi P θ p1 (t + P) = psi P θ p1 t + Real.pi := fun p1 => by
      simp only [psi, hθhalf, hψ]; ring
    have hg2 : γ (t + P) 2 = -γ t 2 := by rw [hanti]; rfl
    have hg3 : γ (t + P) 3 = -γ t 3 := by rw [hanti]; rfl
    ext i; fin_cases i <;>
      simp [Cf, hp, hρper, hg2, hg3, Real.cos_add_pi, Real.sin_add_pi] <;> ring

lemma Big_per (hP : 0 < P) (hanti : ∀ t, γ (t + P) = -γ t) (hρper : ∀ t, ρ (t + P) = ρ t)
    (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) (τ t : ℝ) :
    Big γ P ρ θ τ (t + 2 * P) = Big γ P ρ θ τ t := by
  rw [show t + 2 * P = (t + P) + P by ring, Big_anti hP hanti hρper hθhalf,
    Big_anti hP hanti hρper hθhalf, neg_neg]

end Glue

end

end RegMT


open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegMT

noncomputable section

local notation "sT" => Real.smoothTransition

lemma q_mem (k τ : ℝ) : sT (9 * τ - k) ∈ Icc (0:ℝ) 1 := sT_mem _

/-- An angle function that advances by exactly one turn per period is injective on a half-open
period window, as far as directions are concerned. -/
lemma angle_inj {f : ℝ → ℝ} {P : ℝ} (hf : StrictMono f) (hper : ∀ t, f (t + 2 * P) = f t + 2 * Real.pi)
    {t1 t2 : ℝ} (h1 : t1 ∈ Ioc (-P) P) (h2 : t2 ∈ Ioc (-P) P)
    (hc : Real.cos (f t1) = Real.cos (f t2)) (hs : Real.sin (f t1) = Real.sin (f t2)) : t1 = t2 := by
  have key : ∀ a b, a ∈ Ioc (-P) P → b ∈ Ioc (-P) P → a < b →
      Real.cos (f a) = Real.cos (f b) → Real.sin (f a) = Real.sin (f b) → False := by
    intro a b ha hb hab hc hs
    have he : Complex.exp ((f b : ℂ) * Complex.I) = Complex.exp ((f a : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hn' : f b = f a + 2 * Real.pi * n := by
      have := congrArg Complex.im hn; simp at this; linarith
    have hlt : f a < f b := hf hab
    have hlt2 : f b < f a + 2 * Real.pi := by
      rw [← hper a]; exact hf (by linarith [ha.1, hb.2])
    have hpi := Real.pi_pos
    have h0 : (0:ℝ) < n := by
      by_contra h; push Not at h; nlinarith
    have h1 : (n:ℝ) < 1 := by
      by_contra h; push Not at h; nlinarith
    have : (0:ℤ) < n := by exact_mod_cast h0
    have : n < (1:ℤ) := by exact_mod_cast h1
    omega
  rcases lt_trichotomy t1 t2 with h | h | h
  · exact (key t1 t2 h1 h2 h hc hs).elim
  · exact h
  · exact (key t2 t1 h2 h1 h hc.symm hs.symm).elim

lemma Fs_sq (P a t : ℝ) :
    Fs P a t 0 ^ 2 + Fs P a t 1 ^ 2 + Fs P a t 2 ^ 2 + Fs P a t 3 ^ 2 = 2 := by
  have H1 := Real.sin_sq_add_cos_sq (Real.pi * t / P)
  have H2 := Real.sin_sq_add_cos_sq a
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Fs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination (Real.sqrt 2 ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2)) * H1 +
    Real.sqrt 2 ^ 2 * H2 + hs

section Facts

variable {γ : ℝ → Phase} {P : ℝ} {ρ θ : ℝ → ℝ}

lemma Big_ne (hρpos : ∀ t, 0 < ρ t) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Big γ P ρ θ τ t ≠ 0 := by
  intro h
  have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2
  have e3 := congrFun h 3
  unfold Big at e0 e1 e2 e3
  split_ifs at e0 e1 e2 e3 with hτ6
  · have := Fs_sq P (aS τ) t
    rw [e0, e1, e2, e3] at this; norm_num at this
  · simp only [Cf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.zero_apply] at e0 e1
    have hR : 0 < (1 - q3 τ) + q3 τ * ρ t := by
      have hm := sT_mem (9 * τ - 6)
      have := hρpos t
      simp only [q3]
      rcases eq_or_lt_of_le hm.2 with h' | h'
      · rw [h']; simpa using this
      · nlinarith [hm.1]
    have hc := Real.sin_sq_add_cos_sq (psi P θ (q1 τ) t)
    have c0 : Real.cos (psi P θ (q1 τ) t) = 0 := (mul_eq_zero.1 e0).resolve_left hR.ne'
    have s0 : Real.sin (psi P θ (q1 τ) t) = 0 := (mul_eq_zero.1 e1).resolve_left hR.ne'
    rw [c0, s0] at hc; norm_num at hc

end Facts

section Facts2

variable {γ : ℝ → Phase} {P : ℝ} {ρ θ : ℝ → ℝ}

lemma Fs_hasDerivAt (P a t : ℝ) :
    HasDerivAt (fun t => Fs P a t)
      (Real.sqrt 2 • ![-(Real.sin (Real.pi * t / P)) * (Real.pi / P) * Real.cos a,
        Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.sin a,
        -(Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.cos a),
        -(Real.sin (Real.pi * t / P)) * (Real.pi / P) * Real.sin a]) t := by
  have hψ : HasDerivAt (fun t : ℝ => Real.pi * t / P) (Real.pi / P) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const P
  have hc := hψ.cos
  have hs := hψ.sin
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · show HasDerivAt (fun t => Real.sqrt 2 * (Real.cos (Real.pi * t / P) * Real.cos a)) _ t
    exact ((hc.mul_const _).const_mul _).congr_deriv (by simp; try ring)
  · show HasDerivAt (fun t => Real.sqrt 2 * (Real.sin (Real.pi * t / P) * Real.sin a)) _ t
    exact ((hs.mul_const _).const_mul _).congr_deriv (by simp)
  · show HasDerivAt (fun t => Real.sqrt 2 * -(Real.sin (Real.pi * t / P) * Real.cos a)) _ t
    exact ((hs.mul_const _).neg.const_mul _).congr_deriv (by simp)
  · show HasDerivAt (fun t => Real.sqrt 2 * (Real.cos (Real.pi * t / P) * Real.sin a)) _ t
    exact ((hc.mul_const _).const_mul _).congr_deriv (by simp; try ring)

lemma Big_deriv_pos (hP : 0 < P) (hγd : Differentiable ℝ γ) (hρd : Differentiable ℝ ρ)
    (hθd : Differentiable ℝ θ)
    (hpolar : ∀ t, γ t 0 = ρ t * Real.cos (θ t) ∧ γ t 1 = ρ t * Real.sin (θ t))
    (htrans : ∀ t, 0 < phaseRadialContact (γ t) (deriv γ t)) (hρpos : ∀ t, 0 < ρ t)
    (hθmono : ∀ t, 0 < deriv θ t) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ∃ v, HasDerivAt (Big γ P ρ θ τ) v t ∧ 0 < phaseRadialContact (Big γ P ρ θ τ t) v := by
  by_cases h6 : τ < 1 / 6
  · have hf : Big γ P ρ θ τ = fun t => Fs P (aS τ) t := funext fun t => Big_eq_Fs h6 t
    rw [hf]
    refine ⟨_, Fs_hasDerivAt P (aS τ) t, ?_⟩
    rw [contact_eq]
    have H1 := Real.sin_sq_add_cos_sq (Real.pi * t / P)
    have H2 := Real.sin_sq_add_cos_sq (aS τ)
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hk : 0 < Real.pi / P := div_pos Real.pi_pos hP
    have : (Fs P (aS τ) t 2 * (Real.sqrt 2 • ![-(Real.sin (Real.pi * t / P)) * (Real.pi / P) *
        Real.cos (aS τ), Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.sin (aS τ),
        -(Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.cos (aS τ)),
        -(Real.sin (Real.pi * t / P)) * (Real.pi / P) * Real.sin (aS τ)]) 0 +
      Fs P (aS τ) t 3 * (Real.sqrt 2 • ![-(Real.sin (Real.pi * t / P)) * (Real.pi / P) *
        Real.cos (aS τ), Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.sin (aS τ),
        -(Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.cos (aS τ)),
        -(Real.sin (Real.pi * t / P)) * (Real.pi / P) * Real.sin (aS τ)]) 1 -
      Fs P (aS τ) t 0 * (Real.sqrt 2 • ![-(Real.sin (Real.pi * t / P)) * (Real.pi / P) *
        Real.cos (aS τ), Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.sin (aS τ),
        -(Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.cos (aS τ)),
        -(Real.sin (Real.pi * t / P)) * (Real.pi / P) * Real.sin (aS τ)]) 2 -
      Fs P (aS τ) t 1 * (Real.sqrt 2 • ![-(Real.sin (Real.pi * t / P)) * (Real.pi / P) *
        Real.cos (aS τ), Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.sin (aS τ),
        -(Real.cos (Real.pi * t / P) * (Real.pi / P) * Real.cos (aS τ)),
        -(Real.sin (Real.pi * t / P)) * (Real.pi / P) * Real.sin (aS τ)]) 3) =
        2 * (Real.pi / P) := by
      simp only [Fs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
      linear_combination (Real.sqrt 2 ^ 2 * (Real.pi / P) *
        (Real.sin (aS τ) ^ 2 + Real.cos (aS τ) ^ 2)) * H1 +
        Real.sqrt 2 ^ 2 * (Real.pi / P) * H2 + (Real.pi / P) * hs
    rw [this]; linarith
  · have h9 : 1 / 9 < τ := by push Not at h6; linarith
    have hf : Big γ P ρ θ τ = Cf γ P ρ θ (q1 τ) (q2 τ) (q3 τ) (q4 τ) :=
      funext fun t => Big_eq_Cf h9 t
    rw [hf]
    have hγt := (hγd t).hasDerivAt
    have hρt := (hρd t).hasDerivAt
    have hθt := (hθd t).hasDerivAt
    refine ⟨_, Cf_hasDerivAt (P := P) (p1 := q1 τ) (p2 := q2 τ) (p3 := q3 τ) (p4 := q4 τ)
      hγt hρt hθt, ?_⟩
    exact contact_pos hP hγt hρt hθt hpolar (htrans t) (hρpos t) (hθmono t) (sT_mem _)
      (sT_mem _) (sT_mem _) (sT_mem _) sched

lemma psi_strictMono (hP : 0 < P) (hθd : Differentiable ℝ θ) (hθmono : ∀ t, 0 < deriv θ t)
    {p1 : ℝ} (hp1 : p1 ∈ Icc (0:ℝ) 1) : StrictMono (psi P θ p1) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(psi_hasDerivAt (P := P) (p1 := p1) (hθd t).hasDerivAt).deriv]
  have : 0 < Real.pi / P := div_pos Real.pi_pos hP
  have := hθmono t
  rcases eq_or_lt_of_le hp1.2 with h | h
  · subst h; simpa using this
  · nlinarith [hp1.1]

lemma psi_per (hP : 0 < P) (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) (p1 t : ℝ) :
    psi P θ p1 (t + 2 * P) = psi P θ p1 t + 2 * Real.pi := by
  have h2 : θ (t + 2 * P) = θ t + 2 * Real.pi := by
    rw [show t + 2 * P = (t + P) + P by ring, hθhalf, hθhalf]; ring
  simp only [psi, h2]; field_simp; ring

lemma Big_ray_inj (hP : 0 < P) (hθd : Differentiable ℝ θ) (hθmono : ∀ t, 0 < deriv θ t)
    (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) (hρpos : ∀ t, 0 < ρ t)
    {τ : ℝ} {t1 t2 : ℝ} (h1 : t1 ∈ Ioc (-P) P) (h2 : t2 ∈ Ioc (-P) P) {k : ℝ} (hk : 0 < k)
    (h : Big γ P ρ θ τ t1 = k • Big γ P ρ θ τ t2) : t1 = t2 := by
  by_cases h6 : τ < 1 / 6
  · rw [Big_eq_Fs h6, Big_eq_Fs h6] at h
    have hn1 := Fs_sq P (aS τ) t1
    have hn2 := Fs_sq P (aS τ) t2
    have e : ∀ i, Fs P (aS τ) t1 i = k * Fs P (aS τ) t2 i := fun i => by
      rw [h]; rfl
    rw [e 0, e 1, e 2, e 3] at hn1
    have hk2 : k ^ 2 * (Fs P (aS τ) t2 0 ^ 2 + Fs P (aS τ) t2 1 ^ 2 + Fs P (aS τ) t2 2 ^ 2 +
        Fs P (aS τ) t2 3 ^ 2) = 2 := by linear_combination hn1
    rw [hn2] at hk2
    have hk1 : k = 1 := by nlinarith
    subst hk1
    simp only [one_mul] at e
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp only [Fs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at e0 e1 e2 e3
    have H2 := Real.sin_sq_add_cos_sq (aS τ)
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hc : Real.cos (Real.pi * t1 / P) = Real.cos (Real.pi * t2 / P) := by
      have := mul_left_cancel₀ hs2 e0; have := mul_left_cancel₀ hs2 e3
      nlinarith [sq_nonneg (Real.cos (Real.pi * t1 / P) - Real.cos (Real.pi * t2 / P))]
    have hs : Real.sin (Real.pi * t1 / P) = Real.sin (Real.pi * t2 / P) := by
      have := mul_left_cancel₀ hs2 e1; have := mul_left_cancel₀ hs2 e2
      nlinarith [sq_nonneg (Real.sin (Real.pi * t1 / P) - Real.sin (Real.pi * t2 / P))]
    refine angle_inj (f := fun t => Real.pi * t / P) (P := P) ?_ ?_ h1 h2 hc hs
    · intro a b hab; simp only
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab Real.pi_pos) hP
    · intro t; field_simp; try ring
  · have h9 : 1 / 9 < τ := by push Not at h6; linarith
    rw [Big_eq_Cf h9, Big_eq_Cf h9] at h
    have e0 := congrFun h 0; have e1 := congrFun h 1
    simp only [Cf, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at e0 e1
    have hR : ∀ t, 0 < (1 - q3 τ) + q3 τ * ρ t := by
      intro t
      have hm := sT_mem (9 * τ - 6)
      have := hρpos t
      simp only [q3]
      rcases eq_or_lt_of_le hm.2 with h' | h'
      · rw [h']; simpa using this
      · nlinarith [hm.1]
    set R1 := (1 - q3 τ) + q3 τ * ρ t1
    set R2 := (1 - q3 τ) + q3 τ * ρ t2
    set c1 := Real.cos (psi P θ (q1 τ) t1)
    set s1 := Real.sin (psi P θ (q1 τ) t1)
    set c2 := Real.cos (psi P θ (q1 τ) t2)
    set s2 := Real.sin (psi P θ (q1 τ) t2)
    have H1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have H2 : s2 ^ 2 + c2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hR1 := hR t1; have hR2 := hR t2
    have hsq : R1 ^ 2 = (k * R2) ^ 2 := by
      linear_combination (R1 * c1 + k * (R2 * c2)) * e0 + (R1 * s1 + k * (R2 * s2)) * e1 -
        R1 ^ 2 * H1 + (k * R2) ^ 2 * H2
    have hRR : R1 = k * R2 := by
      have hm : (R1 - k * R2) * (R1 + k * R2) = 0 := by linear_combination hsq
      have hpos : R1 + k * R2 ≠ 0 := by have := mul_pos hk hR2; linarith
      linarith [(mul_eq_zero.1 hm).resolve_right hpos]
    have hc : c1 = c2 := by
      rw [hRR, mul_assoc] at e0
      exact mul_left_cancel₀ (mul_pos hk hR2).ne' (by linarith)
    have hs : s1 = s2 := by
      rw [hRR, mul_assoc] at e1
      exact mul_left_cancel₀ (mul_pos hk hR2).ne' (by linarith)
    exact angle_inj (psi_strictMono hP hθd hθmono (sT_mem _)) (psi_per hP hθhalf _) h1 h2 hc hs

end Facts2

end

end RegMT


open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegMT

noncomputable section

/-! ### Radial normalization -/

def sq4 (y : Phase) : ℝ := zNormSq y + wNormSq y

lemma sq4_pos {y : Phase} (hy : y ≠ 0) : 0 < sq4 y := by
  have : ¬ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0) := by
    rintro ⟨h0, h1, h2, h3⟩; apply hy; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  simp only [sq4, zNormSq, wNormSq]
  by_contra hle; push Not at hle
  apply this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
    sq_nonneg (y 3)]

lemma sq4_smul (r : ℝ) (y : Phase) : sq4 (r • y) = r ^ 2 * sq4 y := by
  simp [sq4, zNormSq, wNormSq]; ring

def sN (y : Phase) : ℝ := (Real.sqrt (sq4 y))⁻¹

lemma rn_eq (y : Phase) : radialNormalize y = sN y • y := rfl

lemma sN_pos {y : Phase} (hy : y ≠ 0) : 0 < sN y := inv_pos.2 (Real.sqrt_pos.2 (sq4_pos hy))

lemma sN_smooth {y : Phase} (hy : y ≠ 0) : ContDiffAt ℝ ∞ sN y := by
  have h1 : ContDiffAt ℝ ∞ sq4 y := by unfold sq4 zNormSq wNormSq; fun_prop
  exact (h1.sqrt (sq4_pos hy).ne').inv (Real.sqrt_pos.2 (sq4_pos hy)).ne'

lemma rn_smooth {y : Phase} (hy : y ≠ 0) : ContDiffAt ℝ ∞ radialNormalize y :=
  (sN_smooth hy).smul contDiffAt_id

lemma rn_mem {y : Phase} (hy : y ≠ 0) : radialNormalize y ∈ unitThreeSphere := by
  show sq4 (radialNormalize y) = 1
  rw [rn_eq, sq4_smul, sN, inv_pow, Real.sq_sqrt (sq4_pos hy).le, inv_mul_cancel₀ (sq4_pos hy).ne']

lemma rn_neg (y : Phase) : radialNormalize (-y) = -radialNormalize y := by
  rw [rn_eq, rn_eq, sN, sN, show -y = (-1 : ℝ) • y by simp, sq4_smul]; simp

lemma rn_smul {y : Phase} {k : ℝ} (hk : 0 < k) : radialNormalize (k • y) = radialNormalize y := by
  rw [rn_eq, rn_eq, sN, sN, sq4_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le,
    smul_smul, mul_inv]
  congr 1; field_simp

lemma rn_eq_imp {x y : Phase} (hx : x ≠ 0) (hy : y ≠ 0) (h : radialNormalize x = radialNormalize y) :
    x = ((sN x)⁻¹ * sN y) • y := by
  rw [rn_eq, rn_eq] at h
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ (sN_pos hx).ne', one_smul]

/-- The radial contact form is homogeneous: normalizing scales it by `1/|y|²`. -/
lemma contact_rn {y v : Phase} (hy : y ≠ 0) (hpos : 0 < phaseRadialContact y v) :
    0 < phaseRadialContact (radialNormalize y) (fderiv ℝ radialNormalize y v) := by
  have hd : HasFDerivAt radialNormalize
      (sN y • ContinuousLinearMap.id ℝ Phase + (fderiv ℝ sN y).smulRight y) y :=
    ((sN_smooth hy).differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id y)
  rw [hd.fderiv, rn_eq]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
  rw [contact_eq] at hpos ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hs := sN_pos hy
  have : (sN y * y 2 * (sN y * v 0 + fderiv ℝ sN y v * y 0) +
      sN y * y 3 * (sN y * v 1 + fderiv ℝ sN y v * y 1) -
      sN y * y 0 * (sN y * v 2 + fderiv ℝ sN y v * y 2) -
      sN y * y 1 * (sN y * v 3 + fderiv ℝ sN y v * y 3)) / 2 =
      sN y ^ 2 * ((y 2 * v 0 + y 3 * v 1 - y 0 * v 2 - y 1 * v 3) / 2) := by ring
  rw [this]; positivity

/-! ### The angle parametrization of the unit circle -/

def toC (u : Plane) : ℂ := ⟨u 0, u 1⟩

def toCL : Plane →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun a b => by apply Complex.ext <;> simp [toC]
      map_smul' := fun r a => by apply Complex.ext <;> simp [toC] }

lemma toCL_apply (u : Plane) : toCL u = toC u := rfl

lemma toC_tangent (u : Plane) : toC (circleTangent u) = Complex.I * toC u := by
  apply Complex.ext <;> simp [toC, circleTangent]

lemma toC_ne {u : Plane} (hu : u ≠ 0) : toC u ≠ 0 := by
  intro h; apply hu
  have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- A smooth branch of the angle, with unit speed along the circle tangent. -/
lemma arg_branch {u : Plane} (hz : toC u ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun v => Complex.arg (toC v)) u ∧
      ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (fun v => Complex.arg (toC v)) L u ∧
        L (circleTangent u) = 1 := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (toC u) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have hfun : (fun v => Complex.arg (toC v)) = fun v => Complex.imCLM (Complex.log (toCL v)) :=
    funext fun v => by simp [toCL_apply, Complex.log_im]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact Complex.imCLM.contDiff.contDiffAt.comp u (hlog.comp u toCL.contDiff.contDiffAt)
  · have hd : HasFDerivAt Complex.log
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (toC u)⁻¹)).restrictScalars ℝ)
        (toC u) :=
      ((Complex.hasStrictDerivAt_log hz).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    refine ⟨Complex.imCLM.comp ((((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (toC u)⁻¹)).restrictScalars ℝ).comp toCL), ?_, ?_⟩
    · rw [hfun]
      exact Complex.imCLM.hasFDerivAt.comp u (hd.comp u toCL.hasFDerivAt)
    · have hne : toC u ≠ 0 := Complex.slitPlane_ne_zero hz
      simp [toCL_apply, toC_tangent, mul_assoc, mul_inv_cancel₀ hne]

end

end RegMT


open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegMT

noncomputable section

lemma toC_neg (u : Plane) : toC (-u) = -toC u := by apply Complex.ext <;> simp [toC]

lemma unit_ne {u : Plane} (hu : u ∈ unitCircle) : u ≠ 0 := by
  rintro rfl; simp [unitCircle, planeNormSq] at hu

lemma norm_toC {u : Plane} (hu : u ∈ unitCircle) : ‖toC u‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have : (toC u).re ^ 2 + (toC u).im ^ 2 = 1 := hu
  rw [this, Real.sqrt_one]

lemma unit_eq_arg {u : Plane} (hu : u ∈ unitCircle) :
    u = ![Real.cos (Complex.arg (toC u)), Real.sin (Complex.arg (toC u))] := by
  have hn := norm_toC hu
  have hne : toC u ≠ 0 := toC_ne (unit_ne hu)
  ext i; fin_cases i
  · show u 0 = Real.cos (Complex.arg (toC u))
    rw [Complex.cos_arg hne, hn, div_one]; rfl
  · show u 1 = Real.sin (Complex.arg (toC u))
    rw [Complex.sin_arg, hn, div_one]; rfl

/-- The shifted branch of the angle differs from the principal one by `0` or `2π`. -/
lemma arg_branch_rel {z : ℂ} (hz : z ≠ 0) :
    Complex.arg (-z) + Real.pi = Complex.arg z ∨
      Complex.arg (-z) + Real.pi = Complex.arg z + 2 * Real.pi := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · right; rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h]; ring
  · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
    have hre : z.re ≠ 0 := by intro h'; apply hz; apply Complex.ext <;> simp [h, h']
    rcases lt_or_gt_of_ne hre with hr | hr
    · left
      rw [hz', ← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (by linarith),
        Complex.arg_ofReal_of_neg hr]; ring
    · right
      rw [hz', ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith),
        Complex.arg_ofReal_of_nonneg hr.le]; ring
  · left; rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]; ring

/-- The antipodal branch relation `arg(-z) = arg z ± π`. -/
lemma arg_neg_rel {z : ℂ} (hz : z ≠ 0) :
    Complex.arg (-z) = Complex.arg z - Real.pi ∨ Complex.arg (-z) = Complex.arg z + Real.pi := by
  rcases arg_branch_rel hz with h | h
  · left; linarith
  · right; linarith

section Main

variable {γ : ℝ → Phase} {P : ℝ} {ρ θ : ℝ → ℝ}

lemma neg_branch {u : Plane} (hz : toC (-u) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun v => Complex.arg (toC (-v))) u ∧
      ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (fun v => Complex.arg (toC (-v))) L u ∧
        L (circleTangent u) = 1 := by
  obtain ⟨hs, L, hL, hL1⟩ := arg_branch hz
  refine ⟨hs.comp u contDiffAt_id.neg, L.comp (-ContinuousLinearMap.id ℝ Plane), ?_, ?_⟩
  · exact hL.comp u (hasFDerivAt_id u).neg
  · have : circleTangent (-u) = -circleTangent u := by ext i; fin_cases i <;> simp [circleTangent]
    show L (-(ContinuousLinearMap.id ℝ Plane (circleTangent u))) = 1
    rw [ContinuousLinearMap.id_apply, ← this]; exact hL1

lemma rn_unit {x : Phase} (hx : sq4 x = 1) : radialNormalize x = x := by
  rw [rn_eq, sN, hx, Real.sqrt_one, inv_one, one_smul]

lemma contact_smul (y v : Phase) (a : ℝ) :
    phaseRadialContact y (a • v) = a * phaseRadialContact y v := by
  rw [contact_eq, contact_eq]; simp; ring

/-- **Monotone case.** A smooth antipodally symmetric loop, positively transverse to the radial
contact form, whose `z`-projection turns strictly counterclockwise once per period, is
equivariantly transversely isotopic (after radial projection) to the positive Hopf circle. -/
theorem monotone_main (γ : ℝ → Phase) (P : ℝ) (hP : 0 < P)
    (hsmooth : ContDiff ℝ ∞ γ) (hanti : ∀ t, γ (t + P) = -γ t)
    (htrans : ∀ t, 0 < phaseRadialContact (γ t) (deriv γ t))
    (ρ θ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ)
    (hρpos : ∀ t, 0 < ρ t) (hθmono : ∀ t, 0 < deriv θ t)
    (hpolar : ∀ t, γ t 0 = ρ t * Real.cos (θ t) ∧ γ t 1 = ρ t * Real.sin (θ t))
    (hρper : ∀ t, ρ (t + P) = ρ t) (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) :
    Nonempty (EquivariantTransverseHopfIsotopy (radialNormalize '' Set.range γ)) := by
  have hγd : Differentiable ℝ γ := hsmooth.differentiable (by simp)
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  set k := P / Real.pi with hk_def
  have hkpos : 0 < k := div_pos hP Real.pi_pos
  have hkpi : k * Real.pi = P := by simp only [k]; field_simp
  set A : Plane → ℝ := fun v => Complex.arg (toC v) with hA_def
  set iso : ℝ × Plane → Phase := fun q => radialNormalize (Big γ P ρ θ q.1 (k * A q.2))
    with hiso_def
  have hBs := Big_smooth (P := P) hsmooth hρ hθ
  have hper : ∀ τ t, Big γ P ρ θ τ (t + 2 * P) = Big γ P ρ θ τ t :=
    Big_per hP hanti hρper hθhalf
  have hant : ∀ τ t, Big γ P ρ θ τ (t + P) = -Big γ P ρ θ τ t := Big_anti hP hanti hρper hθhalf
  -- the shifted branch gives the same curve point
  have hbr : ∀ τ v, v ≠ 0 →
      Big γ P ρ θ τ (k * (Complex.arg (toC (-v)) + Real.pi)) = Big γ P ρ θ τ (k * A v) := by
    intro τ v hv
    rw [toC_neg]
    rcases arg_branch_rel (toC_ne hv) with h | h
    · rw [h]
    · rw [h, mul_add, show k * (2 * Real.pi) = 2 * P by rw [← hkpi]; ring, hper]
  -- a smooth local branch of the parametrization near any nonzero point
  have hloc : ∀ u : Plane, u ≠ 0 → ∃ f : Plane → ℝ, ContDiffAt ℝ ∞ f u ∧
      (∃ L : Plane →L[ℝ] ℝ, HasFDerivAt f L u ∧ L (circleTangent u) = 1) ∧
      ∀ᶠ v in 𝓝 u, ∀ τ, Big γ P ρ θ τ (k * f v) = Big γ P ρ θ τ (k * A v) := by
    intro u hu
    by_cases hz : toC u ∈ Complex.slitPlane
    · obtain ⟨hs, hL⟩ := arg_branch hz
      exact ⟨A, hs, hL, Eventually.of_forall fun v τ => rfl⟩
    · have hz' : toC (-u) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hz ⊢
        push Not at hz
        have hne := toC_ne hu
        have hre : (toC u).re ≠ 0 := by
          intro h; apply hne; apply Complex.ext <;> simp [h, hz.2]
        left; rw [toC_neg]; simp; exact lt_of_le_of_ne hz.1 hre
      obtain ⟨hs, L, hL, hL1⟩ := neg_branch hz'
      refine ⟨fun v => Complex.arg (toC (-v)) + Real.pi, hs.add contDiffAt_const,
        ⟨L, hL.add_const _, hL1⟩, ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hu] with v hv τ
      exact hbr τ v hv
  have hIoc : ∀ u, k * A u ∈ Ioc (-P) P := fun u => by
    have h := Complex.arg_mem_Ioc (toC u)
    constructor
    · rw [← hkpi]; nlinarith [h.1]
    · rw [← hkpi]; nlinarith [h.2]
  have hBig1 : ∀ t, Big γ P ρ θ 1 t = γ t := by
    intro t
    rw [Big_eq_Cf (by norm_num), q1, q2, q3, q4]
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
    exact Cf_one hpolar t
  refine ⟨⟨iso, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- smoothness
    intro τ hτ u hu
    obtain ⟨f, hfs, -, hev⟩ := hloc u (unit_ne hu)
    have hev2 : iso =ᶠ[𝓝 (τ, u)] fun q => radialNormalize (Big γ P ρ θ q.1 (k * f q.2)) := by
      have := (continuous_snd.tendsto (τ, u)).eventually hev
      filter_upwards [this] with q hq
      simp only [iso]; rw [hq q.1]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev2
    have hinner : ContDiffAt ℝ ∞ (fun q : ℝ × Plane => (q.1, k * f q.2)) (τ, u) :=
      contDiffAt_fst.prodMk (contDiffAt_const.mul (hfs.comp (τ, u) contDiffAt_snd))
    have hB : ContDiffAt ℝ ∞ (fun q : ℝ × Plane => Big γ P ρ θ q.1 (k * f q.2)) (τ, u) :=
      hBs.contDiffAt.comp (τ, u) hinner
    exact (rn_smooth (Big_ne hρpos hτ _)).comp (τ, u) hB
  · -- on the sphere
    intro τ hτ u _
    exact rn_mem (Big_ne hρpos hτ _)
  · -- injective
    intro τ hτ u1 hu1 u2 hu2 h
    have h' := rn_eq_imp (Big_ne hρpos hτ _) (Big_ne hρpos hτ _) h
    have hc : 0 < (sN (Big γ P ρ θ τ (k * A u1)))⁻¹ * sN (Big γ P ρ θ τ (k * A u2)) :=
      mul_pos (inv_pos.2 (sN_pos (Big_ne hρpos hτ _))) (sN_pos (Big_ne hρpos hτ _))
    have ht := Big_ray_inj hP hθd hθmono hθhalf hρpos (hIoc u1) (hIoc u2) hc h'
    have hA : A u1 = A u2 := mul_left_cancel₀ hkpos.ne' ht
    rw [unit_eq_arg hu1, unit_eq_arg hu2]
    simp only [A] at hA; rw [hA]
  · -- antipodal
    intro τ hτ u hu
    simp only [iso]
    rw [← rn_neg]
    congr 1
    simp only [A]
    rw [toC_neg]
    rcases arg_neg_rel (toC_ne (unit_ne hu)) with h | h
    · rw [h, mul_sub, hkpi]
      have := hant τ (k * Complex.arg (toC u) - P)
      rw [sub_add_cancel] at this
      rw [this, neg_neg]
    · rw [h, mul_add, hkpi, hant]
  · -- positivity
    intro τ hτ u hu
    obtain ⟨f, hfs, ⟨L, hL, hL1⟩, hev⟩ := hloc u (unit_ne hu)
    set t0 := k * f u
    obtain ⟨v0, hv0, hpos⟩ := Big_deriv_pos hP hγd hρd hθd hpolar htrans hρpos hθmono hτ t0
    set c := Big γ P ρ θ τ t0
    have hc : c ≠ 0 := Big_ne hρpos hτ t0
    have hev' : (fun v => iso (τ, v)) =ᶠ[𝓝 u]
        fun v => radialNormalize (Big γ P ρ θ τ (k * f v)) := by
      filter_upwards [hev] with v hv
      simp only [iso]; rw [hv τ]
    have h1 : HasFDerivAt (Big γ P ρ θ τ) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v0)
        (k * f u) := hv0.hasFDerivAt
    have hg : HasFDerivAt (fun v => Big γ P ρ θ τ (k * f v))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v0).comp (k • L)) u :=
      HasFDerivAt.comp (g := Big γ P ρ θ τ) u h1 (hL.const_mul k)
    have hN : HasFDerivAt radialNormalize (fderiv ℝ radialNormalize c) c :=
      ((rn_smooth hc).differentiableAt (by simp)).hasFDerivAt
    have hall : HasFDerivAt (fun v => radialNormalize (Big γ P ρ θ τ (k * f v)))
        ((fderiv ℝ radialNormalize c).comp
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v0).comp (k • L))) u :=
      HasFDerivAt.comp (g := radialNormalize) u hN hg
    have hiso : iso (τ, u) = radialNormalize c := by
      simp only [iso, c, t0]; rw [(hev.self_of_nhds τ)]
    rw [hev'.fderiv_eq, hall.fderiv, hiso]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hL1, smul_eq_mul, mul_one]
    rw [map_smul, contact_smul]
    exact mul_pos hkpos (contact_rn hc hpos)
  · -- start
    intro u hu
    simp only [iso]
    rw [Big_eq_Fs (by norm_num)]
    have ha : aS 0 = 0 := by
      simp only [aS, mul_zero]; rw [Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero]
    rw [ha]
    have hψ : Real.pi * (k * A u) / P = A u := by
      rw [show Real.pi * (k * A u) = (k * Real.pi) * A u by ring, hkpi]; field_simp
    simp only [Fs, hψ, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, neg_zero]
    rw [rn_smul (by positivity)]
    have hu' := unit_eq_arg hu
    have hx : (![Real.cos (A u), 0, -Real.sin (A u), 0] : Phase) = standardHopfCircle u := by
      conv_rhs => rw [hu']
      ext i; fin_cases i <;> simp [standardHopfCircle, A]
    rw [hx]
    apply rn_unit
    have : planeNormSq u = 1 := hu
    simp [sq4, zNormSq, wNormSq, standardHopfCircle, planeNormSq] at this ⊢; linarith
  · -- finish
    ext p
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨γ (k * A u), ⟨_, rfl⟩, by simp only [iso]; rw [hBig1]⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      set u : Plane := ![Real.cos (Real.pi * t / P), Real.sin (Real.pi * t / P)]
      have hu : u ∈ unitCircle := by
        show u 0 ^ 2 + u 1 ^ 2 = 1
        simp [u, Real.cos_sq_add_sin_sq]
      have htoC : toC u = Complex.exp ((Real.pi * t / P : ℝ) * Complex.I) := by
        apply Complex.ext
        · show u 0 = (Complex.exp (((Real.pi * t / P : ℝ) : ℂ) * Complex.I)).re
          rw [Complex.exp_ofReal_mul_I_re]; rfl
        · show u 1 = (Complex.exp (((Real.pi * t / P : ℝ) : ℂ) * Complex.I)).im
          rw [Complex.exp_ofReal_mul_I_im]; rfl
      have hAu : A u = Real.pi * t / P -
          toIocDiv Real.two_pi_pos (-Real.pi) (Real.pi * t / P) • (2 * Real.pi) := by
        simp only [A]; rw [htoC, Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul]
      have hγper : Function.Periodic γ (2 * P) := fun s => by
        rw [show s + 2 * P = (s + P) + P by ring, hanti, hanti, neg_neg]
      refine ⟨u, hu, ?_⟩
      simp only [iso]
      rw [hBig1, hAu]
      congr 1
      set n := toIocDiv Real.two_pi_pos (-Real.pi) (Real.pi * t / P)
      have : k * (Real.pi * t / P - n • (2 * Real.pi)) = t - n • (2 * P) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_sub, show k * (Real.pi * t / P) = t by
          simp only [k]; field_simp, show k * ((n : ℝ) * (2 * Real.pi)) = n * (2 * P) by
          rw [← hkpi]; ring]
      rw [this, hγper.sub_zsmul_eq]

end Main

end

end RegMT


open scoped ContDiff in
open BirkhoffGlobalSection in
theorem solution
    (γ : ℝ → Phase) (P : ℝ) (hP : 0 < P)
    (hsmooth : ContDiff ℝ ∞ γ) (hanti : ∀ t, γ (t + P) = -γ t)
    (htrans : ∀ t, 0 < phaseRadialContact (γ t) (deriv γ t))
    (ρ θ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ)
    (hρpos : ∀ t, 0 < ρ t) (hθmono : ∀ t, 0 < deriv θ t)
    (hpolar : ∀ t, γ t 0 = ρ t * Real.cos (θ t) ∧ γ t 1 = ρ t * Real.sin (θ t))
    (hρper : ∀ t, ρ (t + P) = ρ t) (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) :
    Nonempty (EquivariantTransverseHopfIsotopy (radialNormalize '' Set.range γ)) :=
  RegMT.monotone_main γ P hP hsmooth hanti htrans ρ θ hρ hθ hρpos hθmono hpolar hρper hθhalf
