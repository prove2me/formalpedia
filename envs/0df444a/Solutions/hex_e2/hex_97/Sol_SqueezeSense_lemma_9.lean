-- Prove2me | solution 1 for SqueezeSense.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-12T00:32:11.574167+00:00
-- url     : https://prove2.me/submissions/05c700dc-4ceb-4766-be85-8bb79230dc67

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
/-
# Lemma 9 of arXiv:2609.38678v1: the total-variation distance between two one-dimensional
Gaussians with equal variance, in the three forms (C12)--(C14).

This file is self-contained: it imports only `Mathlib` and the platform definition modules, and
proves the platform statement `SqueezeSense.lemma_9` outright, with a top-level
namespace-free `theorem solution` of exactly its type.
-/

/-! ### from TV.lean -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real NNReal

namespace SqueezeSense

noncomputable section

/-! ## Elementary properties of the standard Gaussian density `φ = gaussianPDFReal 0 1` -/

lemma phi_pos (x : ℝ) : 0 < gaussianPDFReal 0 1 x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma phi_even (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, neg_sq]

lemma phi_le_iff (a b : ℝ) : gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 b ↔ b ^ 2 ≤ a ^ 2 := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hc : (0:ℝ) < (Real.sqrt (2 * π))⁻¹ := by positivity
  have key : (Real.sqrt (2 * π))⁻¹ * rexp (-a ^ 2 / 2) ≤ (Real.sqrt (2 * π))⁻¹ * rexp (-b ^ 2 / 2)
      ↔ rexp (-a ^ 2 / 2) ≤ rexp (-b ^ 2 / 2) :=
    ⟨fun h => le_of_mul_le_mul_left h hc, fun h => mul_le_mul_of_nonneg_left h hc.le⟩
  rw [key, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

lemma phi_abs_mono (u t : ℝ) (ht : 0 < t) :
    gaussianPDFReal 0 1 (u + t) ≤ gaussianPDFReal 0 1 (u - t) ↔ 0 ≤ u := by
  rw [phi_le_iff]
  constructor
  · intro h; nlinarith [h, ht]
  · intro h; nlinarith [h, ht]

lemma phi_integral_one : ∫ x, gaussianPDFReal 0 1 x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma phi_integrable : Integrable (gaussianPDFReal 0 1) :=
  integrable_gaussianPDFReal 0 1

lemma phi_add_integrable (t : ℝ) : Integrable (fun u : ℝ => gaussianPDFReal 0 1 (u + t)) := by
  simpa [sub_eq_add_neg] using phi_integrable.comp_sub_right (-t)

lemma phi_sub_integrable (t : ℝ) : Integrable (fun u : ℝ => gaussianPDFReal 0 1 (u - t)) :=
  phi_integrable.comp_sub_right t

/-! ## Half-line substitutions -/

lemma shift_Iic (c d : ℝ) (f : ℝ → ℝ) :
    ∫ u in Iic c, f (u + d) = ∫ x in Iic (c + d), f x := by
  have himg : (fun u : ℝ => u + d) '' Iic c = Iic (c + d) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [mem_Iic] at hu ⊢; linarith
    · intro hx
      refine ⟨x - d, ?_, ?_⟩
      · simp only [mem_Iic] at hx ⊢; linarith
      · ring
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (F := ℝ) (s := Iic c) (f := fun u : ℝ => u + d) (f' := fun _ => 1)
    measurableSet_Iic (fun u _ => by
      have h' : HasDerivAt (fun u : ℝ => u + d) 1 u := by
        simpa using (hasDerivAt_id u).add_const d
      exact h'.hasDerivWithinAt) (fun x _ y _ hxy => by simpa using hxy) f
  rw [himg] at h
  simpa [abs_one] using h.symm

lemma shift_Ioi (c d : ℝ) (f : ℝ → ℝ) :
    ∫ u in Ioi c, f (u + d) = ∫ x in Ioi (c + d), f x := by
  have himg : (fun u : ℝ => u + d) '' Ioi c = Ioi (c + d) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [mem_Ioi] at hu ⊢; linarith
    · intro hx
      refine ⟨x - d, ?_, ?_⟩
      · simp only [mem_Ioi] at hx ⊢; linarith
      · ring
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (F := ℝ) (s := Ioi c) (f := fun u : ℝ => u + d) (f' := fun _ => 1)
    measurableSet_Ioi (fun u _ => by
      have h' : HasDerivAt (fun u : ℝ => u + d) 1 u := by
        simpa using (hasDerivAt_id u).add_const d
      exact h'.hasDerivWithinAt) (fun x _ y _ hxy => by simpa using hxy) f
  rw [himg] at h
  simpa [abs_one] using h.symm

lemma neg_Iio (c : ℝ) (f : ℝ → ℝ) :
    ∫ u in Ioi c, f (-u) = ∫ x in Iio (-c), f x := by
  have himg : (fun u : ℝ => -u) '' Ioi c = Iio (-c) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [mem_Ioi] at hu
      simp only [mem_Iio]; linarith
    · intro hx
      refine ⟨-x, ?_, ?_⟩
      · simp only [mem_Iio] at hx
        simp only [mem_Ioi]; linarith
      · ring
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (F := ℝ) (s := Ioi c) (f := fun u : ℝ => -u) (f' := fun _ => -1)
    measurableSet_Ioi (fun u _ => (hasDerivAt_id u).neg.hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa using hxy) f
  rw [himg] at h
  simpa [abs_neg, abs_one] using h.symm

lemma neg_Iic (c : ℝ) (f : ℝ → ℝ) :
    ∫ u in Iic c, f (-u) = ∫ x in Ici (-c), f x := by
  have himg : (fun u : ℝ => -u) '' Iic c = Ici (-c) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [mem_Iic] at hu
      simp only [mem_Ici]; linarith
    · intro hx
      refine ⟨-x, ?_, ?_⟩
      · simp only [mem_Ici] at hx
        simp only [mem_Iic]; linarith
      · ring
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (F := ℝ) (s := Iic c) (f := fun u : ℝ => -u) (f' := fun _ => -1)
    measurableSet_Iic (fun u _ => (hasDerivAt_id u).neg.hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa using hxy) f
  rw [himg] at h
  simpa [abs_neg, abs_one] using h.symm

/-! ## The standard Gaussian half-line integrals -/

lemma phi_split (c : ℝ) :
    (∫ x in Iic c, gaussianPDFReal 0 1 x) + ∫ x in Ioi c, gaussianPDFReal 0 1 x = 1 := by
  have h := MeasureTheory.integral_add_compl (μ := volume) (f := gaussianPDFReal 0 1)
    (s := Iic c) measurableSet_Iic phi_integrable
  rw [phi_integral_one] at h
  rw [← h]
  congr 2
  ext x
  simp

lemma phi_Iic_zero : ∫ x in Iic (0:ℝ), gaussianPDFReal 0 1 x = 1/2 := by
  have h1 : ∫ u in Iic (0:ℝ), gaussianPDFReal 0 1 (-u) = ∫ x in Ici (0:ℝ), gaussianPDFReal 0 1 x := by
    simpa using neg_Iic 0 (gaussianPDFReal 0 1)
  have h2 : ∫ u in Iic (0:ℝ), gaussianPDFReal 0 1 (-u) = ∫ x in Iic (0:ℝ), gaussianPDFReal 0 1 x := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro x _; exact phi_even x
  have h3 : ∫ x in Ici (0:ℝ), gaussianPDFReal 0 1 x = ∫ x in Ioi (0:ℝ), gaussianPDFReal 0 1 x :=
    integral_Ici_eq_integral_Ioi
  have h4 := phi_split 0
  linarith

lemma phi_Iic_neg (c : ℝ) :
    ∫ x in Iic (-c), gaussianPDFReal 0 1 x = ∫ x in Ioi c, gaussianPDFReal 0 1 x := by
  have h1 : ∫ u in Ioi (-c), gaussianPDFReal 0 1 (-u) = ∫ x in Iio c, gaussianPDFReal 0 1 x := by
    have h := neg_Iio (-c) (gaussianPDFReal 0 1)
    simpa using h
  have h2 : ∫ u in Ioi (-c), gaussianPDFReal 0 1 (-u) = ∫ x in Ioi (-c), gaussianPDFReal 0 1 x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _; exact phi_even x
  have h3 : ∫ x in Iio c, gaussianPDFReal 0 1 x = ∫ x in Iic c, gaussianPDFReal 0 1 x :=
    integral_Iic_eq_integral_Iio.symm
  have h4 := phi_split (-c)
  have h5 := phi_split c
  linarith

lemma phi_Iic_add (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Iic t, gaussianPDFReal 0 1 x
      = 1/2 + ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x := by
  have hunion : Iic t = Iic (0:ℝ) ∪ Ioc (0:ℝ) t := by
    ext x
    simp only [mem_Iic, mem_union, mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x 0 with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
    · rintro (h | ⟨h, h'⟩)
      · linarith
      · linarith
  have hdisj : Disjoint (Iic (0:ℝ)) (Ioc (0:ℝ) t) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [mem_Iic] at hx
    simp only [mem_Ioc] at hx'
    linarith [hx'.1]
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc phi_integrable.integrableOn
    phi_integrable.integrableOn, phi_Iic_zero, intervalIntegral.integral_of_le ht]

/-! ## The standard-case total-variation identity -/

lemma core_abs (t : ℝ) (ht : 0 < t) :
    ∫ u, |gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)|
      = 2 * (2 * (∫ x in Iic t, gaussianPDFReal 0 1 x) - 1) := by
  have h1 := phi_add_integrable t
  have h2 := phi_sub_integrable t
  have hD : Integrable (fun u : ℝ => gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)) :=
    h1.sub h2
  have hnonneg : ∀ u ∈ Iic (0:ℝ),
      |gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)|
        = gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t) := by
    intro u hu
    have hu0 : u ≤ 0 := hu
    have hcmp := phi_abs_mono u t ht
    have hge : gaussianPDFReal 0 1 (u - t) ≤ gaussianPDFReal 0 1 (u + t) := by
      by_contra hc
      rw [not_le] at hc
      have h2' : 0 ≤ u := hcmp.mp hc.le
      have huz : u = 0 := le_antisymm hu0 h2'
      subst huz
      simp only [zero_add, zero_sub, phi_even] at hc
      exact absurd hc (lt_irrefl _)
    exact abs_of_nonneg (by linarith)
  have hnonpos : ∀ u ∈ Ioi (0:ℝ),
      |gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)|
        = -(gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hcmp := phi_abs_mono u t ht
    have : gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t) ≤ 0 := by
      have hle : gaussianPDFReal 0 1 (u + t) ≤ gaussianPDFReal 0 1 (u - t) :=
        hcmp.mpr hu0.le
      linarith
    rw [abs_of_nonpos this]
  have hsplit := MeasureTheory.integral_add_compl (μ := volume)
    (f := fun u : ℝ => |gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)|)
    (s := Iic (0:ℝ)) measurableSet_Iic hD.abs
  have hcompl : (Iic (0:ℝ))ᶜ = Ioi (0:ℝ) := by
    ext x; simp
  rw [hcompl, setIntegral_congr_fun measurableSet_Iic hnonneg,
    setIntegral_congr_fun measurableSet_Ioi hnonpos] at hsplit
  -- now compute both half-line integrals
  have eA : ∫ u in Iic (0:ℝ), gaussianPDFReal 0 1 (u + t) = ∫ x in Iic t, gaussianPDFReal 0 1 x := by
    simpa using shift_Iic 0 t (gaussianPDFReal 0 1)
  have eB : ∫ u in Iic (0:ℝ), gaussianPDFReal 0 1 (u - t) = ∫ x in Iic (-t), gaussianPDFReal 0 1 x := by
    simpa [sub_eq_add_neg] using shift_Iic 0 (-t) (gaussianPDFReal 0 1)
  have eC : ∫ u in Ioi (0:ℝ), gaussianPDFReal 0 1 (u + t) = ∫ x in Ioi t, gaussianPDFReal 0 1 x := by
    simpa using shift_Ioi 0 t (gaussianPDFReal 0 1)
  have eD : ∫ u in Ioi (0:ℝ), gaussianPDFReal 0 1 (u - t) = ∫ x in Ioi (-t), gaussianPDFReal 0 1 x := by
    simpa [sub_eq_add_neg] using shift_Ioi 0 (-t) (gaussianPDFReal 0 1)
  have e1 : ∫ u in Iic (0:ℝ), (gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t))
      = (∫ x in Iic t, gaussianPDFReal 0 1 x) - ∫ x in Iic (-t), gaussianPDFReal 0 1 x := by
    rw [integral_sub h1.integrableOn h2.integrableOn, eA, eB]
  have e2 : ∫ u in Ioi (0:ℝ), -(gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t))
      = (∫ x in Ioi (-t), gaussianPDFReal 0 1 x) - ∫ x in Ioi t, gaussianPDFReal 0 1 x := by
    rw [integral_neg, integral_sub h1.integrableOn h2.integrableOn, eC, eD]
    ring
  have e3 : ∫ x in Ioi (-t), gaussianPDFReal 0 1 x
      = 1 - ∫ x in Iic (-t), gaussianPDFReal 0 1 x := by
    linarith [phi_split (-t)]
  rw [e1, e2, e3] at hsplit
  have e4 : ∫ x in Iic (-t), gaussianPDFReal 0 1 x = ∫ x in Ioi t, gaussianPDFReal 0 1 x :=
    phi_Iic_neg t
  rw [e4] at hsplit
  have e5 : ∫ x in Ioi t, gaussianPDFReal 0 1 x = 1 - ∫ x in Iic t, gaussianPDFReal 0 1 x := by
    linarith [phi_split t]
  rw [e5] at hsplit
  rw [← hsplit]
  ring_nf

/-- Standard-case total-variation identity: the `L¹` distance between two unit-variance
standard Gaussians with means differing by `2t` equals `2 ∫₀ᵗ φ`. -/
theorem core (t : ℝ) (ht : 0 < t) :
    (1 / 2) * ∫ u, |gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)|
      = 2 * ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x := by
  rw [core_abs t ht, phi_Iic_add t ht.le]
  ring

end

end SqueezeSense


/-! ### from TVGen.lean -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real NNReal

namespace SqueezeSense

noncomputable section

lemma gauss_affine {V : ℝ≥0} (hV : 0 < V) (m x : ℝ) :
    gaussianPDFReal m V x
      = (Real.sqrt V)⁻¹ * gaussianPDFReal 0 1 ((x - m) / Real.sqrt V) := by
  have hVr : (0:ℝ) < (V:ℝ) := by exact_mod_cast hV
  have hs : (0:ℝ) < Real.sqrt (V:ℝ) := Real.sqrt_pos.2 hVr
  have hs2 : Real.sqrt (V:ℝ) ^ 2 = (V:ℝ) := Real.sq_sqrt hVr.le
  have hne : Real.sqrt (V:ℝ) ≠ 0 := hs.ne'
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hsqrt : Real.sqrt (2 * π * (V:ℝ)) = Real.sqrt (2 * π) * Real.sqrt (V:ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
  rw [hsqrt, mul_inv, ← mul_assoc]
  congr 1
  · ring
  · rw [show -(((x - m) / Real.sqrt (V:ℝ)) ^ 2) / 2 = -(x - m) ^ 2 / (2 * (V:ℝ)) from by
      field_simp
      rw [hs2]]

/-- Change of variables `x = a u + b` in a Lebesgue integral on `ℝ`. -/
lemma integral_affine {a b : ℝ} (ha : 0 < a) (F : ℝ → ℝ) :
    ∫ x, F x = a * ∫ u, F (a * u + b) := by
  have himg : (fun u : ℝ => a * u + b) '' univ = univ := by
    ext x
    constructor
    · intro _; exact mem_univ x
    · intro _
      refine ⟨(x - b) / a, mem_univ _, ?_⟩
      field_simp
      ring
  have hinj : InjOn (fun u : ℝ => a * u + b) univ := by
    intro x _ y _ hxy
    have h : a * x = a * y := by linarith
    exact mul_left_cancel₀ ha.ne' h
  have hderiv : ∀ u ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun u : ℝ => a * u + b) a univ u := by
    intro u _
    have h : HasDerivAt (fun u : ℝ => a * u + b) a u := by
      simpa using (hasDerivAt_id u).const_mul a |>.add_const b
    exact h.hasDerivWithinAt
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (F := ℝ) (s := univ) (f := fun u : ℝ => a * u + b) (f' := fun _ => a)
    MeasurableSet.univ hderiv hinj F
  rw [himg] at h
  rw [abs_of_pos ha] at h
  have h2 : ∫ x, F x = ∫ x, a * F (a * x + b) := by simpa using h
  rw [h2, integral_const_mul]

/-- Clause 1 of `lemma_9`, general form, in the case `m₁ ≤ m₂`. -/
theorem tv_clause1_le {V : ℝ≥0} (hV : 0 < V) {m₁ m₂ : ℝ} (hle : m₁ ≤ m₂) :
    (1 / 2) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x|
      = 2 * ∫ x in (0:ℝ)..(|m₁ - m₂| / (2 * Real.sqrt V)), gaussianPDFReal 0 1 x := by
  rcases lt_or_eq_of_le hle with hlt | heq
  swap
  · subst heq
    simp
  have hVr : (0:ℝ) < (V:ℝ) := by exact_mod_cast hV
  have hs : (0:ℝ) < Real.sqrt (V:ℝ) := Real.sqrt_pos.2 hVr
  set s := Real.sqrt (V:ℝ) with hsdef
  set mid := (m₁ + m₂) / 2 with hmidd
  set t := (m₂ - m₁) / (2 * s) with htd
  have hmid1 : (mid - m₁) / s = t := by
    rw [hmidd, htd]
    field_simp
    ring
  have hmid2 : (mid - m₂) / s = -t := by
    rw [hmidd, htd]
    field_simp
    ring
  have htpos : 0 < t := by
    rw [htd]
    exact div_pos (sub_pos.mpr hlt) (by positivity)
  -- pointwise identity after the change of variables
  have hpt : ∀ u : ℝ,
      |gaussianPDFReal m₁ V (s * u + mid) - gaussianPDFReal m₂ V (s * u + mid)|
        = s⁻¹ * |gaussianPDFReal 0 1 (u + t) - gaussianPDFReal 0 1 (u - t)| := by
    intro u
    have key1 : s * t = mid - m₁ := by
      have h2 := hmid1
      field_simp at h2
      linarith
    have key2 : s * (-t) = mid - m₂ := by
      have h2 := hmid2
      field_simp at h2
      linarith
    have e1 : gaussianPDFReal m₁ V (s * u + mid)
        = s⁻¹ * gaussianPDFReal 0 1 (u + t) := by
      rw [gauss_affine hV]
      have har : s * u + mid - m₁ = s * (u + t) := by rw [mul_add, key1]; ring
      rw [har]
      congr 2
      simp only [hsdef]
      field_simp
    have e2 : gaussianPDFReal m₂ V (s * u + mid)
        = s⁻¹ * gaussianPDFReal 0 1 (u - t) := by
      rw [gauss_affine hV]
      have har : s * u + mid - m₂ = s * (u + (-t)) := by rw [mul_add, key2]; ring
      rw [har, ← sub_eq_add_neg]
      congr 2
      simp only [hsdef]
      field_simp
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have key : ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x|
      = s * ∫ u, |gaussianPDFReal m₁ V (s * u + mid) - gaussianPDFReal m₂ V (s * u + mid)| := by
    have h := integral_affine (a := s) (b := mid) hs
      (fun x => |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x|)
    simpa using h
  rw [key, integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  rw [show (1/2:ℝ) * (s * (s⁻¹ * ∫ a, |gaussianPDFReal 0 1 (a + t) - gaussianPDFReal 0 1 (a - t)|))
      = (1/2:ℝ) * ∫ a, |gaussianPDFReal 0 1 (a + t) - gaussianPDFReal 0 1 (a - t)| from by
    rw [← mul_assoc s s⁻¹, mul_inv_cancel₀ hs.ne', one_mul]]
  rw [core t htpos]
  have habs : |m₁ - m₂| = m₂ - m₁ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  rw [habs, ← htd]

/-- Clause 1 of `lemma_9` in full generality (no order assumption on the means). -/
theorem tv_clause1 {V : ℝ≥0} (hV : 0 < V) (m₁ m₂ : ℝ) :
    (1 / 2) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x|
      = 2 * ∫ x in (0:ℝ)..(|m₁ - m₂| / (2 * Real.sqrt V)), gaussianPDFReal 0 1 x := by
  rcases le_total m₁ m₂ with h | h
  · exact tv_clause1_le hV h
  · have h' := tv_clause1_le hV (m₁ := m₂) (m₂ := m₁) h
    have e1 : (fun x => |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x|)
        = fun x => |gaussianPDFReal m₂ V x - gaussianPDFReal m₁ V x| := by
      funext x; exact abs_sub_comm _ _
    rw [e1, abs_sub_comm m₁ m₂]
    exact h'

/-- The integrand is bounded by its value at `0` on `[0,t]`. -/
lemma phi_interval_le (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x ≤ t * (Real.sqrt (2 * π))⁻¹ := by
  have hcont : Continuous fun x : ℝ => gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal_def]
    fun_prop
  have hc : (0:ℝ) < (Real.sqrt (2 * π))⁻¹ := by positivity
  have h : ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x ≤ ∫ x in (0:ℝ)..t, (Real.sqrt (2 * π))⁻¹ := by
    refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
      intervalIntegrable_const ?_
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : rexp (-x ^ 2 / 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    calc (Real.sqrt (2 * π))⁻¹ * rexp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * π))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hc.le
      _ = (Real.sqrt (2 * π))⁻¹ := mul_one _
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h

/-- Clause 2 of `lemma_9`. -/
theorem tv_clause2 {V : ℝ≥0} (hV : 0 < V) (m₁ m₂ : ℝ) :
    (1 / 2) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x|
      ≤ |m₁ - m₂| / Real.sqrt (2 * π * V) := by
  have hVr : (0:ℝ) < (V:ℝ) := by exact_mod_cast hV
  have hs : (0:ℝ) < Real.sqrt (V:ℝ) := Real.sqrt_pos.2 hVr
  have ht : (0:ℝ) ≤ |m₁ - m₂| / (2 * Real.sqrt (V:ℝ)) := by positivity
  rw [tv_clause1 hV m₁ m₂]
  have hb := phi_interval_le (|m₁ - m₂| / (2 * Real.sqrt (V:ℝ))) ht
  have hsqrt : Real.sqrt (2 * π * (V:ℝ)) = Real.sqrt (2 * π) * Real.sqrt (V:ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
  have key : 2 * (|m₁ - m₂| / (2 * Real.sqrt (V:ℝ)) * (Real.sqrt (2 * π))⁻¹)
      = |m₁ - m₂| / Real.sqrt (2 * π * (V:ℝ)) := by
    rw [hsqrt]
    field_simp
  linarith [hb, key]

/-- Clause 3 of `lemma_9`. -/
theorem tv_clause3 {V : ℝ≥0} (hV : 0 < V) (m₁ m₂ : ℝ) :
    |m₁ - m₂| / Real.sqrt (2 * π * V)
      = Real.sqrt (2 / π) * (|m₁ - m₂| / (2 * Real.sqrt V)) := by
  have hVr : (0:ℝ) < (V:ℝ) := by exact_mod_cast hV
  have hs : (0:ℝ) < Real.sqrt (V:ℝ) := Real.sqrt_pos.2 hVr
  have hsp : (0:ℝ) < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : Real.sqrt (2 * π * (V:ℝ)) = Real.sqrt 2 * Real.sqrt π * Real.sqrt (V:ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hdiv : Real.sqrt (2 / π) = Real.sqrt 2 / Real.sqrt π := Real.sqrt_div' 2 Real.pi_pos.le
  have h22 : (Real.sqrt 2) ^ 2 = 2 := by
    rw [sq, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  rw [hsqrt, hdiv]
  field_simp
  rw [h22]

/-- `lemma_9` reduced to its only analytic clause (clause 4): the platform statement verbatim,
with the fourth conjunct supplied as a hypothesis. -/
theorem lemma_9_of_clause4 (V : NNReal) (hV : 0 < V) (m₁ m₂ : ℝ)
    (h4 : (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        1 - (1 / 6 * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2) +
          Real.sqrt (2 / Real.pi) * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2 / 2) /
            (|m₁ - m₂| / (2 * Real.sqrt V) + 1))) :
    (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| =
        2 * ∫ x in (0 : ℝ)..(|m₁ - m₂| / (2 * Real.sqrt V)), gaussianPDFReal 0 1 x ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) ∧
      |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) =
        Real.sqrt (2 / Real.pi) * (|m₁ - m₂| / (2 * Real.sqrt V)) ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        1 - (1 / 6 * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2) +
          Real.sqrt (2 / Real.pi) * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2 / 2) /
            (|m₁ - m₂| / (2 * Real.sqrt V) + 1)) :=
  ⟨tv_clause1 hV m₁ m₂, tv_clause2 hV m₁ m₂, tv_clause3 hV m₁ m₂, h4⟩

end

end SqueezeSense


/-! ### from TVClause4.lean -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real NNReal

namespace SqueezeSense

noncomputable section

/-- `√(2/π) e^{-u²/2} = 2 φ(u)`, the bridge between the platform's clause-4 right-hand side
and the total-variation computation. -/
theorem sqrt_two_div_pi_mul_exp (u : ℝ) :
    Real.sqrt (2 / π) * Real.exp (-u ^ 2 / 2) = 2 * gaussianPDFReal 0 1 u := by
  have hsp : (0:ℝ) < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : (Real.sqrt 2) ^ 2 = 2 := by
    rw [sq, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hdiv : Real.sqrt (2 / π) = Real.sqrt 2 / Real.sqrt π := Real.sqrt_div' 2 Real.pi_pos.le
  have hsqrt : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π := by
    rw [Real.sqrt_mul (by positivity)]
  rw [hdiv, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [hsqrt]
  field_simp
  nlinarith [h22]

/-- The quantity `D` whose nonnegativity is equivalent to clause 4 of `lemma_9`. -/
noncomputable def TVD (t : ℝ) : ℝ :=
  1/2 - Real.exp (-t ^ 2) / 12 - gaussianPDFReal 0 1 t / (t + 1)
    - ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x

/-- Clause 4 of `lemma_9` (for `t = |m₁-m₂|/(2√V)`) is equivalent to `TVD t ≥ 0`. -/
theorem clause4_iff (t : ℝ) :
    (1 - (1/6 * Real.exp (-t ^ 2) + Real.sqrt (2 / π) * Real.exp (-t ^ 2 / 2) / (t + 1))
        - 2 * ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x) = 2 * TVD t := by
  rw [sqrt_two_div_pi_mul_exp]
  simp only [TVD]
  ring

end

end SqueezeSense


/-! ### from Num.lean -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real NNReal

namespace SqueezeSense

noncomputable section

/-! ## Constants and the shape of the standard Gaussian density -/

/-- `√(2π)/6`, the constant appearing in `TVD'`. -/
def cc : ℝ := Real.sqrt (2 * Real.pi) / 6

/-- `1/√(2π)`, the normalising constant of `φ = gaussianPDFReal 0 1`. -/
def RR : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma sqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)

/-- Antitonicity of inversion on the positive reals, in the form used below. -/
lemma inv_anti {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le ha h

lemma phi_eq (x : ℝ) : gaussianPDFReal 0 1 x = RR * Real.exp (-(x ^ 2) / 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  norm_num [RR]

lemma phi_mul_sqrt (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.sqrt (2 * Real.pi) = Real.exp (-(x ^ 2) / 2) := by
  rw [phi_eq, RR]
  field_simp

lemma exp_neg_sq_eq (x : ℝ) :
    Real.exp (-(x ^ 2)) = Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) := by
  rw [← Real.exp_add]
  ring_nf

/-! ## Elementary numerical bound for `exp` -/

/-- For `u ≥ 0`, `e^{-u} ≤ 1 - u + u²/2`. -/
lemma exp_neg_le_one_sub_add_sq (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  set g : ℝ → ℝ := fun v => 1 - v + v ^ 2 / 2 - Real.exp (-v) with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hcont : Continuous g := by
    have hgg : g = fun v : ℝ => 1 - v + v ^ 2 / 2 - Real.exp (-v) := rfl
    rw [hgg]; fun_prop
  have hderiv : ∀ v : ℝ, HasDerivAt g (-1 + v + Real.exp (-v)) v := by
    intro v
    have hsq : HasDerivAt (fun w : ℝ => w ^ 2 / 2) v v := by
      have h0 := (hasDerivAt_pow 2 v).div_const 2
      simpa using h0
    have hexp : HasDerivAt (fun w : ℝ => Real.exp (-w)) (- Real.exp (-v)) v := by
      have h1 : HasDerivAt (fun w : ℝ => -w) (-1 : ℝ) v := hasDerivAt_neg v
      have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (Real.exp (-v) * (-1)) v := h1.exp
      have h3 : Real.exp (-v) * (-1) = -Real.exp (-v) := by ring
      rw [h3] at h2
      exact h2
    have hlin : HasDerivAt (fun w : ℝ => (1:ℝ) - w) (-1) v := by
      have h0 := (hasDerivAt_id v).const_sub (1:ℝ)
      simpa using h0
    have h := (hlin.add hsq).sub hexp
    have hval : (-1 : ℝ) + v - (- Real.exp (-v)) = -1 + v + Real.exp (-v) := by ring
    rw [hval] at h
    exact h
  have hmono : ∀ a b : ℝ, a ≤ b → g a ≤ g b := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | heq
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun v => -1 + v + Real.exp (-v)) hlt
        hcont.continuousOn (fun v _ => hderiv v)
      have hge : 0 ≤ -1 + c + Real.exp (-c) := by
        have h1 := Real.one_sub_le_exp_neg c
        linarith
      rw [hslope] at hge
      have hpos : (0:ℝ) < b - a := by linarith
      have h2 : 0 ≤ (g b - g a) / (b - a) := hge
      rw [div_nonneg_iff] at h2
      rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩
      · linarith
      · linarith
    · rw [heq]
  have := hmono 0 u hu
  rw [hg0] at this
  simpa [hg] using this

/-- `√(2π)` lies in `[2.50661, 2.50664]`. -/
lemma sqrt2pi_bounds :
    (2.50661:ℝ) ≤ Real.sqrt (2 * Real.pi) ∧ Real.sqrt (2 * Real.pi) ≤ 2.50664 := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  constructor
  · have h : ((2.50661:ℝ)) ^ 2 ≤ 2 * Real.pi := by nlinarith
    calc (2.50661:ℝ) = Real.sqrt ((2.50661:ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h
  · have h : 2 * Real.pi ≤ ((2.50664:ℝ)) ^ 2 := by nlinarith
    calc Real.sqrt (2 * Real.pi) ≤ Real.sqrt ((2.50664:ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (2.50664:ℝ) := Real.sqrt_sq (by norm_num)

lemma cc_lower : (0.41776:ℝ) ≤ cc := by
  have h := sqrt2pi_bounds.1
  rw [cc]; linarith

lemma cc_upper : cc ≤ 0.41778 := by
  have h := sqrt2pi_bounds.2
  rw [cc]; linarith

lemma RR_upper : RR ≤ 0.398946 := by
  have h := sqrt2pi_bounds.1
  have hp : (0:ℝ) < 2.50661 := by norm_num
  rw [RR]
  calc (Real.sqrt (2 * Real.pi))⁻¹ ≤ ((2.50661:ℝ))⁻¹ := inv_anti hp h
    _ ≤ 0.398946 := by norm_num

/-! ### `exp` bounds at the specific rational points used below -/

lemma exp_036125_ge : (1.4299:ℝ) ≤ Real.exp 0.36125 := by
  have h := Real.sum_le_exp_of_nonneg (x := (0.36125:ℝ)) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢
  linarith

lemma exp_036125_le : Real.exp 0.36125 ≤ 1.65 := by
  have h := Real.exp_bound' (x := (0.36125:ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢
  linarith

lemma exp_neg_036125_le : Real.exp (-0.36125) ≤ 0.6969 := by
  rw [Real.exp_neg]
  have h : (1.4349262:ℝ) ≤ Real.exp 0.36125 := by
    have h0 := Real.sum_le_exp_of_nonneg (x := (0.36125:ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num at h0 ⊢
    linarith
  have hp : (0:ℝ) < 1.4349262 := by norm_num
  calc (Real.exp (0.36125:ℝ))⁻¹ ≤ ((1.4349262:ℝ))⁻¹ := inv_anti hp h
    _ ≤ 0.6969 := by norm_num

lemma exp_neg_036125_ge : (0.69:ℝ) ≤ Real.exp (-0.36125) := by
  rw [Real.exp_neg]
  have h : Real.exp 0.36125 ≤ 1.44927 := by
    have h0 := Real.exp_bound' (x := (0.36125:ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num at h0 ⊢
    linarith
  calc (0.69:ℝ) ≤ ((1.44927:ℝ))⁻¹ := by norm_num
    _ ≤ (Real.exp (0.36125:ℝ))⁻¹ := inv_anti (Real.exp_pos _) h

lemma exp_neg_07225_le : Real.exp (-0.7225) ≤ 0.4865 := by
  rw [Real.exp_neg]
  have h : (2.0554985:ℝ) ≤ Real.exp 0.7225 := by
    have h0 := Real.sum_le_exp_of_nonneg (x := (0.7225:ℝ)) (by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num at h0 ⊢
    linarith
  have hp : (0:ℝ) < 2.0554985 := by norm_num
  calc (Real.exp (0.7225:ℝ))⁻¹ ≤ ((2.0554985:ℝ))⁻¹ := inv_anti hp h
    _ ≤ 0.4865 := by norm_num

lemma exp_neg_05_le : Real.exp (-0.5) ≤ 0.6067 := by
  rw [Real.exp_neg]
  have h : (1.6485322:ℝ) ≤ Real.exp 0.5 := by
    have h0 := Real.sum_le_exp_of_nonneg (x := (0.5:ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num at h0 ⊢
    linarith
  have hp : (0:ℝ) < 1.6485322 := by norm_num
  calc (Real.exp (0.5:ℝ))⁻¹ ≤ ((1.6485322:ℝ))⁻¹ := inv_anti hp h
    _ ≤ 0.6067 := by norm_num

lemma exp_neg_072_le : Real.exp (-0.72) ≤ 0.4874 := by
  rw [Real.exp_neg]
  have h : (2.0517030:ℝ) ≤ Real.exp 0.72 := by
    have h0 := Real.sum_le_exp_of_nonneg (x := (0.72:ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num at h0 ⊢
    linarith
  have hp : (0:ℝ) < 2.0517030 := by norm_num
  calc (Real.exp (0.72:ℝ))⁻¹ ≤ ((2.0517030:ℝ))⁻¹ := inv_anti hp h
    _ ≤ 0.4874 := by norm_num

lemma exp_neg_072_ge : (0.4866:ℝ) ≤ Real.exp (-0.72) := by
  rw [Real.exp_neg]
  have h : Real.exp 0.72 ≤ 2.0550752 := by
    have h0 := Real.exp_bound' (x := (0.72:ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
    norm_num at h0 ⊢
    linarith
  calc (0.4866:ℝ) ≤ ((2.0550752:ℝ))⁻¹ := by norm_num
    _ ≤ (Real.exp (0.72:ℝ))⁻¹ := inv_anti (Real.exp_pos _) h

end

end SqueezeSense


/-! ### from Main.lean -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real NNReal

namespace SqueezeSense

noncomputable section

/-! ## Derivatives of the elementary pieces -/

/-- Transport a `HasDerivAt` statement along a pointwise equality of functions. -/
lemma hasDerivAt_congr_fun {f g : ℝ → ℝ} {f' : ℝ} {x : ℝ} (h : HasDerivAt f f' x)
    (hfg : ∀ u, g u = f u) : HasDerivAt g f' x :=
  h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

lemma hasDerivAt_id_add_one (x : ℝ) : HasDerivAt (fun u : ℝ => u + 1) 1 x :=
  (hasDerivAt_id x).add_const 1

lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (1 * x + x * 1) x :=
    hasDerivAt_congr_fun h (fun u => by simp [Pi.mul_apply]; ring)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_add_one_sq (x : ℝ) : HasDerivAt (fun u : ℝ => (u + 1) ^ 2) (2 * (x + 1)) x := by
  have h := (hasDerivAt_id_add_one x).mul (hasDerivAt_id_add_one x)
  have h1 : HasDerivAt (fun u : ℝ => (u + 1) ^ 2) (1 * (x + 1) + (x + 1) * 1) x :=
    hasDerivAt_congr_fun h (fun u => by simp [Pi.mul_apply]; ring)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_cube (x : ℝ) : HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by
  have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).mul (hasDerivAt_id x)
  have h1 : HasDerivAt (fun u : ℝ => u ^ 3)
      ((1 * x + x * 1) * x + (x * x) * 1) x :=
    hasDerivAt_congr_fun h (fun u => by simp [Pi.mul_apply]; ring)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_fifth (x : ℝ) : HasDerivAt (fun u : ℝ => u ^ 5) (5 * x ^ 4) x := by
  have hid := hasDerivAt_id x
  have h := (((hid.mul hid).mul hid).mul (hid.mul hid))
  have h1 : HasDerivAt (fun u : ℝ => u ^ 5)
      (((1 * x + x * 1) * x + (x * x) * 1) * (x * x) + (x * x * x) * (1 * x + x * 1)) x :=
    hasDerivAt_congr_fun h (fun u => by simp [Pi.mul_apply]; ring)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_poly (u : ℝ) :
    HasDerivAt (fun v : ℝ => v - v ^ 3 / 6 + v ^ 5 / 40) (1 - u ^ 2 / 2 + u ^ 4 / 8) u := by
  have hid : HasDerivAt (fun v : ℝ => v) (1:ℝ) u := hasDerivAt_id u
  have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (u ^ 2 / 2) u :=
    (hasDerivAt_cube u).div_const 6 |>.congr_deriv (by ring)
  have h5 : HasDerivAt (fun v : ℝ => v ^ 5 / 40) (u ^ 4 / 8) u :=
    (hasDerivAt_fifth u).div_const 40 |>.congr_deriv (by ring)
  have h := (hid.sub h3).add h5
  exact h.congr_deriv (by ring)

lemma hasDerivAt_exp_neg_sq_half (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) (-x * Real.exp (-(x ^ 2) / 2)) x := by
  have hsq := (hasDerivAt_sq x).const_mul (-(1/2))
  have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-(1/2) * (2 * x)) x :=
    hasDerivAt_congr_fun hsq (fun u => by simp [Pi.mul_apply]; ring)
  have h2 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-x) x := h1.congr_deriv (by ring)
  have h3 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := h2.exp
  exact h3.congr_deriv (by ring)

lemma hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2))) (-2 * x * Real.exp (-(x ^ 2))) x := by
  have h := (hasDerivAt_exp_neg_sq_half x).mul (hasDerivAt_exp_neg_sq_half x)
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2)))
      (-x * Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)
        + Real.exp (-(x ^ 2) / 2) * (-x * Real.exp (-(x ^ 2) / 2))) x :=
    hasDerivAt_congr_fun h (fun u => by
      simp only [Pi.mul_apply]
      rw [← Real.exp_add]
      ring_nf)
  refine h1.congr_deriv ?_
  have hE : Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) = Real.exp (-(x ^ 2)) :=
    (exp_neg_sq_eq x).symm
  calc -x * Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)
        + Real.exp (-(x ^ 2) / 2) * (-x * Real.exp (-(x ^ 2) / 2))
      = -2 * x * (Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)) := by ring
    _ = -2 * x * Real.exp (-(x ^ 2)) := by rw [hE]

lemma hasDerivAt_phi (x : ℝ) :
    HasDerivAt (fun u : ℝ => gaussianPDFReal 0 1 u) (-(x * gaussianPDFReal 0 1 x)) x := by
  have h := (hasDerivAt_exp_neg_sq_half x).const_mul RR
  have h1 : HasDerivAt (fun u : ℝ => gaussianPDFReal 0 1 u)
      (RR * (-x * Real.exp (-(x ^ 2) / 2))) x :=
    hasDerivAt_congr_fun h (fun u => phi_eq u)
  refine h1.congr_deriv ?_
  rw [phi_eq x]
  ring

lemma phi_continuous : Continuous (fun u : ℝ => gaussianPDFReal 0 1 u) := by
  simp only [gaussianPDFReal_def]
  fun_prop

lemma hasDerivAt_phi_div (x : ℝ) (hx : x + 1 ≠ 0) :
    HasDerivAt (fun u : ℝ => gaussianPDFReal 0 1 u / (u + 1))
      (-(gaussianPDFReal 0 1 x * (x ^ 2 + x + 1) / (x + 1) ^ 2)) x := by
  have h := (hasDerivAt_phi x).div (hasDerivAt_id_add_one x) hx
  have h1 : HasDerivAt (fun u : ℝ => gaussianPDFReal 0 1 u / (u + 1))
      (((-(x * gaussianPDFReal 0 1 x)) * (x + 1) - gaussianPDFReal 0 1 x * 1) / (x + 1) ^ 2) x :=
    hasDerivAt_congr_fun h (fun u => rfl)
  refine h1.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_integral_phi (x : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ v in (0:ℝ)..u, gaussianPDFReal 0 1 v)
      (gaussianPDFReal 0 1 x) x :=
  intervalIntegral.integral_hasDerivAt_right (phi_continuous.intervalIntegrable 0 x)
    (phi_continuous.stronglyMeasurableAtFilter volume (𝓝 x)) phi_continuous.continuousAt

/-! ## `TVD` and its derivative -/

lemma TVD_hasDerivAt (t : ℝ) (ht : t + 1 ≠ 0) :
    HasDerivAt TVD (t * Real.exp (-(t ^ 2)) / 6 - t * gaussianPDFReal 0 1 t / (t + 1) ^ 2) t := by
  have hA : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2)) / 12)
      (-(t * Real.exp (-(t ^ 2)) / 6)) t := by
    have h := (hasDerivAt_exp_neg_sq t).div_const 12
    exact h.congr_deriv (by ring)
  have h1 : HasDerivAt (fun u : ℝ => (1:ℝ) / 2 - Real.exp (-(u ^ 2)) / 12)
      (t * Real.exp (-(t ^ 2)) / 6) t := by
    have h := (hasDerivAt_const t (1/2 : ℝ)).sub hA
    exact h.congr_deriv (by ring)
  have h2 := hasDerivAt_phi_div t ht
  have h12 := h1.sub h2
  have h3 := hasDerivAt_integral_phi t
  have h123 := h12.sub h3
  refine h123.congr_deriv (by field_simp; ring)

lemma TVD_continuousAt {t : ℝ} (ht : t + 1 ≠ 0) : ContinuousAt TVD t := by
  have h1 : ContinuousAt (fun u : ℝ => (1:ℝ)/2 - Real.exp (-(u ^ 2)) / 12) t := by fun_prop
  have h2 : ContinuousAt (fun u : ℝ => gaussianPDFReal 0 1 u / (u + 1)) t :=
    phi_continuous.continuousAt.div ((continuous_id.add continuous_const).continuousAt) ht
  have h3 : ContinuousAt (fun u : ℝ => ∫ v in (0:ℝ)..u, gaussianPDFReal 0 1 v) t :=
    (hasDerivAt_integral_phi t).continuousAt
  have hfun : TVD = ((fun u : ℝ => (1:ℝ)/2 - Real.exp (-(u ^ 2)) / 12)
      - fun u : ℝ => gaussianPDFReal 0 1 u / (u + 1))
      - fun u : ℝ => ∫ v in (0:ℝ)..u, gaussianPDFReal 0 1 v := by
    funext u
    simp only [Pi.sub_apply, TVD]
  rw [hfun]
  exact (h1.sub h2).sub h3

lemma TVD_continuousOn_Icc {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn TVD (Icc a b) := by
  intro x hx
  exact (TVD_continuousAt (by have h : 0 ≤ x := le_trans ha hx.1; linarith)).continuousWithinAt

/-! ## The multiplier `k` -/

/-- The function whose comparison with `1` gives the sign of `TVD'`. -/
def k (t : ℝ) : ℝ := cc * (t + 1) ^ 2 * Real.exp (-(t ^ 2) / 2)

lemma k_hasDerivAt (x : ℝ) :
    HasDerivAt k (cc * Real.exp (-(x ^ 2) / 2) * (x + 1) * (2 - x - x ^ 2)) x := by
  have hprod := (hasDerivAt_add_one_sq x).mul (hasDerivAt_exp_neg_sq_half x)
  have h := hprod.const_mul cc
  have h1 : HasDerivAt (fun u : ℝ => cc * (u + 1) ^ 2 * Real.exp (-(u ^ 2) / 2))
      (cc * (2 * (x + 1) * Real.exp (-(x ^ 2) / 2)
        + (x + 1) ^ 2 * (-x * Real.exp (-(x ^ 2) / 2)))) x :=
    hasDerivAt_congr_fun h (fun u => by simp only [Pi.mul_apply]; ring)
  have h2 : HasDerivAt k (cc * (2 * (x + 1) * Real.exp (-(x ^ 2) / 2)
        + (x + 1) ^ 2 * (-x * Real.exp (-(x ^ 2) / 2)))) x :=
    hasDerivAt_congr_fun h1 (fun u => rfl)
  exact h2.congr_deriv (by ring)

lemma k_continuous : Continuous k := by
  have hkk : k = fun t : ℝ => cc * (t + 1) ^ 2 * Real.exp (-(t ^ 2) / 2) := rfl
  rw [hkk]
  fun_prop

lemma k_deriv_nonneg {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    0 ≤ cc * Real.exp (-(x ^ 2) / 2) * (x + 1) * (2 - x - x ^ 2) := by
  have hcc : 0 < cc := by rw [cc]; positivity
  have he : 0 < Real.exp (-(x ^ 2) / 2) := Real.exp_pos _
  have hx1 : 0 < x + 1 := by linarith
  have hq : 0 ≤ 2 - x - x ^ 2 := by nlinarith
  have hprod : 0 ≤ cc * Real.exp (-(x ^ 2) / 2) * (x + 1) :=
    mul_nonneg (mul_nonneg (le_of_lt hcc) (le_of_lt he)) (le_of_lt hx1)
  exact mul_nonneg hprod hq

lemma k_deriv_nonpos {x : ℝ} (h1 : 1 < x) :
    cc * Real.exp (-(x ^ 2) / 2) * (x + 1) * (2 - x - x ^ 2) ≤ 0 := by
  have hcc : 0 < cc := by rw [cc]; positivity
  have he : 0 < Real.exp (-(x ^ 2) / 2) := Real.exp_pos _
  have hx1 : 0 < x + 1 := by linarith
  have hq : 2 - x - x ^ 2 ≤ 0 := by nlinarith
  have hprod : 0 ≤ cc * Real.exp (-(x ^ 2) / 2) * (x + 1) :=
    mul_nonneg (mul_nonneg (le_of_lt hcc) (le_of_lt he)) (le_of_lt hx1)
  exact mul_nonpos_of_nonneg_of_nonpos hprod hq

lemma k_mono {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) : k a ≤ k b := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope k
      (fun x => cc * Real.exp (-(x ^ 2) / 2) * (x + 1) * (2 - x - x ^ 2)) hlt
      k_continuous.continuousOn (fun x _ => k_hasDerivAt x)
    have h1 : -1 < c := lt_of_le_of_lt ha hc.1
    have h2 : c < 1 := lt_of_lt_of_le hc.2 hb
    have hnn := k_deriv_nonneg h1 h2
    rw [hslope] at hnn
    have hpos : (0:ℝ) < b - a := by linarith
    rw [div_nonneg_iff] at hnn
    rcases hnn with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  · rw [heq]

lemma k_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : k b ≤ k a := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope k
      (fun x => cc * Real.exp (-(x ^ 2) / 2) * (x + 1) * (2 - x - x ^ 2)) hlt
      k_continuous.continuousOn (fun x _ => k_hasDerivAt x)
    have h1 : 1 < c := lt_of_le_of_lt ha hc.1
    have hnp := k_deriv_nonpos h1
    rw [hslope] at hnp
    have hpos : (0:ℝ) < b - a := by linarith
    rw [div_nonpos_iff] at hnp
    rcases hnp with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  · rw [heq]

lemma k_085_le_one : k 0.85 ≤ 1 := by
  rw [k]
  have h1 : cc ≤ 0.41778 := cc_upper
  have h2 : Real.exp (-((0.85:ℝ) ^ 2) / 2) ≤ 0.6969 := by
    have h := exp_neg_036125_le
    convert h using 2
    norm_num
  have h3 : (0:ℝ) < Real.exp (-((0.85:ℝ) ^ 2) / 2) := Real.exp_pos _
  have h4 : (0:ℝ) ≤ cc := le_of_lt (by rw [cc]; positivity)
  nlinarith [h1, h2, h3, h4]

lemma k_12_le_one : k 1.2 ≤ 1 := by
  rw [k]
  have h1 : cc ≤ 0.41778 := cc_upper
  have h2 : Real.exp (-((1.2:ℝ) ^ 2) / 2) ≤ 0.4874 := by
    have h := exp_neg_072_le
    convert h using 2
    norm_num
  have h3 : (0:ℝ) < Real.exp (-((1.2:ℝ) ^ 2) / 2) := Real.exp_pos _
  have h4 : (0:ℝ) ≤ cc := le_of_lt (by rw [cc]; positivity)
  nlinarith [h1, h2, h3, h4]

lemma k_one_le : k 1 ≤ 1 + 1/61 := by
  rw [k]
  have h1 : cc ≤ 0.41778 := cc_upper
  have h2 : Real.exp (-((1:ℝ) ^ 2) / 2) ≤ 0.6067 := by
    have h := exp_neg_05_le
    convert h using 2
    norm_num
  have h3 : (0:ℝ) < Real.exp (-((1:ℝ) ^ 2) / 2) := Real.exp_pos _
  have h4 : (0:ℝ) ≤ cc := le_of_lt (by rw [cc]; positivity)
  nlinarith [h1, h2, h3, h4]

lemma k_085_ge : 1 - 1/61 ≤ k 0.85 := by
  rw [k]
  have h1 : (0.41776:ℝ) ≤ cc := cc_lower
  have h2 : (0.69:ℝ) ≤ Real.exp (-((0.85:ℝ) ^ 2) / 2) := by
    have h := exp_neg_036125_ge
    convert h using 2
    norm_num
  have h3 : (0:ℝ) ≤ Real.exp (-((0.85:ℝ) ^ 2) / 2) := le_of_lt (Real.exp_pos _)
  nlinarith [h1, h2, h3]

lemma k_12_ge : 1 - 1/61 ≤ k 1.2 := by
  rw [k]
  have h1 : (0.41776:ℝ) ≤ cc := cc_lower
  have h2 : (0.4866:ℝ) ≤ Real.exp (-((1.2:ℝ) ^ 2) / 2) := by
    have h := exp_neg_072_ge
    convert h using 2
    norm_num
  have h3 : (0:ℝ) ≤ Real.exp (-((1.2:ℝ) ^ 2) / 2) := le_of_lt (Real.exp_pos _)
  nlinarith [h1, h2, h3]

lemma k_le_one_of_le_085 {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 0.85) : k t ≤ 1 :=
  (k_mono h0 (by norm_num) h1).trans k_085_le_one

lemma k_le_one_of_ge_12 {t : ℝ} (h : 1.2 ≤ t) : k t ≤ 1 :=
  (k_anti (by norm_num) h).trans k_12_le_one

lemma k_band {t : ℝ} (h1 : 0.85 ≤ t) (h2 : t ≤ 1.2) : |k t - 1| ≤ 1/61 := by
  have hleft : 1 - 1/61 ≤ k t := by
    rcases le_total t 1 with h | h
    · exact (k_mono (by linarith) (by linarith) h1).trans' k_085_ge
    · exact (k_anti (by linarith) h2).trans' k_12_ge
  have hright : k t ≤ 1 + 1/61 := by
    rcases le_total t 1 with h | h
    · exact (k_mono (by linarith) (by linarith) h).trans k_one_le
    · exact (k_anti (by norm_num) h).trans k_one_le
  rw [abs_le]
  constructor <;> linarith

/-! ## The sign of `TVD'` -/

lemma TVD_hasDerivAt' (t : ℝ) (ht : t + 1 ≠ 0) :
    HasDerivAt TVD ((t * gaussianPDFReal 0 1 t / (t + 1) ^ 2) * (k t - 1)) t := by
  have h := TVD_hasDerivAt t ht
  have hS : (0:ℝ) < Real.sqrt (2 * Real.pi) := sqrt2pi_pos
  have hphi' : gaussianPDFReal 0 1 t = Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi) := by
    rw [eq_div_iff hS.ne']
    exact phi_mul_sqrt t
  have hexp : Real.exp (-(t ^ 2)) = Real.exp (-(t ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) :=
    exp_neg_sq_eq t
  have hval : t * Real.exp (-(t ^ 2)) / 6 - t * gaussianPDFReal 0 1 t / (t + 1) ^ 2
      = (t * gaussianPDFReal 0 1 t / (t + 1) ^ 2) * (k t - 1) := by
    rw [hphi', hexp, k]
    simp only [cc]
    have hne : (t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp
    try ring
  exact h.congr_deriv hval

lemma TVD_deriv_eq (t : ℝ) (ht : t + 1 ≠ 0) :
    deriv TVD t = (t * gaussianPDFReal 0 1 t / (t + 1) ^ 2) * (k t - 1) :=
  (TVD_hasDerivAt' t ht).deriv

lemma TVD_deriv_nonpos_of_le_085 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.85) : deriv TVD t ≤ 0 := by
  have ht : t + 1 ≠ 0 := by positivity
  rw [TVD_deriv_eq t ht]
  have hk : k t ≤ 1 := k_le_one_of_le_085 (by linarith) h1
  have hphi : 0 ≤ gaussianPDFReal 0 1 t := le_of_lt (phi_pos t)
  have hcoef : 0 ≤ t * gaussianPDFReal 0 1 t / (t + 1) ^ 2 := by positivity
  nlinarith [hk, hcoef]

lemma TVD_deriv_nonpos_of_ge_12 {t : ℝ} (h : 1.2 ≤ t) : deriv TVD t ≤ 0 := by
  have ht : t + 1 ≠ 0 := by linarith
  rw [TVD_deriv_eq t ht]
  have hk : k t ≤ 1 := k_le_one_of_ge_12 h
  have hphi : 0 ≤ gaussianPDFReal 0 1 t := le_of_lt (phi_pos t)
  have hcoef : 0 ≤ t * gaussianPDFReal 0 1 t / (t + 1) ^ 2 := by positivity
  nlinarith [hk, hcoef]

/-! ## Monotonicity of `TVD` -/

lemma TVD_anti_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0.85) (hab : a ≤ b) : TVD b ≤ TVD a := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope TVD (deriv TVD) hlt
      (TVD_continuousOn_Icc (b := b) ha) (fun x hx => by
        have hx0 : 0 ≤ x := le_trans ha (le_of_lt hx.1)
        have hx1 : x + 1 ≠ 0 := by linarith
        have hd := TVD_hasDerivAt' x hx1
        rw [← TVD_deriv_eq x hx1] at hd
        exact hd)
    have h1 : 0 ≤ c := by linarith [hc.1]
    have h2 : c ≤ 0.85 := by linarith [hc.2, hb]
    have hnp := TVD_deriv_nonpos_of_le_085 h1 h2
    rw [hslope] at hnp
    have hpos : (0:ℝ) < b - a := by linarith
    rw [div_nonpos_iff] at hnp
    rcases hnp with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  · rw [heq]

lemma TVD_anti_Ici {a b : ℝ} (ha : 1.2 ≤ a) (hab : a ≤ b) : TVD b ≤ TVD a := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope TVD (deriv TVD) hlt
      (TVD_continuousOn_Icc (b := b) (by linarith)) (fun x hx => by
        have hx1 : x + 1 ≠ 0 := by have h : 1.2 < x := lt_of_le_of_lt ha hx.1; linarith
        have hd := TVD_hasDerivAt' x hx1
        rw [← TVD_deriv_eq x hx1] at hd
        exact hd)
    have h1 : 1.2 ≤ c := by linarith [hc.1]
    have hnp := TVD_deriv_nonpos_of_ge_12 h1
    rw [hslope] at hnp
    have hpos : (0:ℝ) < b - a := by linarith
    rw [div_nonpos_iff] at hnp
    rcases hnp with ⟨h3, _⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  · rw [heq]

/-! ## The numerical bounds at `0.85` -/

lemma phi_085_le : gaussianPDFReal 0 1 0.85 ≤ 0.2781 := by
  have h1 : RR ≤ 0.398946 := RR_upper
  have h2 : Real.exp (-((0.85:ℝ) ^ 2) / 2) ≤ 0.6969 := by
    have h := exp_neg_036125_le
    convert h using 2
    norm_num
  have h3 : (0:ℝ) < RR := by rw [RR]; positivity
  have h4 : (0:ℝ) < Real.exp (-((0.85:ℝ) ^ 2) / 2) := Real.exp_pos _
  rw [phi_eq]
  nlinarith [h1, h2, h3, h4]

lemma integral_phi_le_085 : ∫ x in (0:ℝ)..0.85, gaussianPDFReal 0 1 x ≤ 0.3027 := by
  have hpt : ∀ x ∈ Icc (0:ℝ) 0.85, gaussianPDFReal 0 1 x ≤ RR * (1 - x ^ 2 / 2 + x ^ 4 / 8) := by
    intro x hx
    have hx2 : (0:ℝ) ≤ x ^ 2 / 2 := by nlinarith [hx.1]
    have h := exp_neg_le_one_sub_add_sq (x ^ 2 / 2) hx2
    have hle : Real.exp (-(x ^ 2) / 2) ≤ 1 - x ^ 2 / 2 + x ^ 4 / 8 := by
      have heq : -(x ^ 2) / 2 = -(x ^ 2 / 2) := by ring
      rw [heq]
      have h' : 1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 = 1 - x ^ 2 / 2 + x ^ 4 / 8 := by ring
      rw [← h']
      exact h
    have hRR : (0:ℝ) < RR := by rw [RR]; positivity
    rw [phi_eq]
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hRR)
  have hcont : Continuous (fun x : ℝ => RR * (1 - x ^ 2 / 2 + x ^ 4 / 8)) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) (by norm_num : (0:ℝ) ≤ 0.85)
    (phi_continuous.intervalIntegrable 0 0.85) (hcont.intervalIntegrable 0 0.85) hpt
  have hInt : ∫ x in (0:ℝ)..0.85, (1 - x ^ 2 / 2 + x ^ 4 / 8) = 0.85 - 0.85 ^ 3 / 6 + 0.85 ^ 5 / 40 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => v - v ^ 3 / 6 + v ^ 5 / 40)
      (f' := fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 8) (fun u _ => hasDerivAt_poly u)
      ((by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 8)).intervalIntegrable 0 0.85)]
    norm_num
  have hval : ∫ x in (0:ℝ)..0.85, RR * (1 - x ^ 2 / 2 + x ^ 4 / 8)
      = RR * (0.85 - 0.85 ^ 3 / 6 + 0.85 ^ 5 / 40) := by
    rw [intervalIntegral.integral_const_mul, hInt]
  rw [hval] at hmono
  have h1 : RR ≤ 0.398946 := RR_upper
  have h2 : (0:ℝ) ≤ RR := le_of_lt (by rw [RR]; positivity)
  have h3 : (0:ℝ) ≤ 0.85 - 0.85 ^ 3 / 6 + 0.85 ^ 5 / 40 := by norm_num
  nlinarith [hmono, h1, h2, h3]

lemma TVD_085 : (1/200:ℝ) ≤ TVD 0.85 := by
  have h1 : Real.exp (-((0.85:ℝ) ^ 2)) / 12 ≤ 0.4865/12 := by
    have h := exp_neg_07225_le
    have he : -((0.85:ℝ) ^ 2) = -0.7225 := by norm_num
    rw [he]
    linarith
  have h2 : gaussianPDFReal 0 1 0.85 / (0.85 + 1) ≤ 0.2781/1.85 := by
    have h := phi_085_le
    have hpos : (0:ℝ) < 0.85 + 1 := by norm_num
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 1.85)]
    nlinarith [h]
  have h3 : ∫ x in (0:ℝ)..0.85, gaussianPDFReal 0 1 x ≤ 0.3027 := integral_phi_le_085
  simp only [TVD]
  linarith

/-! ## `TVD'` is small on the band `[0.85, 1.2]` -/

lemma TVD_deriv_abs_le {c : ℝ} (h1 : 0.85 ≤ c) (h2 : c ≤ 1.2) : |deriv TVD c| ≤ 1/182 := by
  have hc1 : c + 1 ≠ 0 := by linarith
  rw [TVD_deriv_eq c hc1, abs_mul]
  have hk : |k c - 1| ≤ 1/61 := k_band h1 h2
  have hcpos : (0:ℝ) ≤ c := by linarith
  have hcoef : 0 ≤ c * gaussianPDFReal 0 1 c / (c + 1) ^ 2 := by
    have := phi_pos c
    positivity
  have hcoef2 : c * gaussianPDFReal 0 1 c / (c + 1) ^ 2 ≤ 0.33372 := by
    have hp1 : gaussianPDFReal 0 1 c ≤ gaussianPDFReal 0 1 0.85 := by
      rw [phi_le_iff]
      nlinarith [h1]
    have hp2 : gaussianPDFReal 0 1 0.85 ≤ 0.2781 := phi_085_le
    have hsq : (0:ℝ) < (c + 1) ^ 2 := by positivity
    have hphi : 0 ≤ gaussianPDFReal 0 1 c := le_of_lt (phi_pos c)
    rw [div_le_iff₀ hsq]
    nlinarith [hp1, hp2, hphi, hcpos]
  have habs : |c * gaussianPDFReal 0 1 c / (c + 1) ^ 2| = c * gaussianPDFReal 0 1 c / (c + 1) ^ 2 :=
    abs_of_nonneg hcoef
  rw [habs]
  nlinarith [hk, hcoef, hcoef2]

lemma TVD_band {t : ℝ} (h1 : 0.85 ≤ t) (h2 : t ≤ 1.2) :
    TVD 0.85 - TVD t ≤ (1/182) * (t - 0.85) := by
  rcases lt_or_eq_of_le h1 with hlt | heq
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope TVD (deriv TVD) hlt
      (TVD_continuousOn_Icc (b := t) (by norm_num)) (fun x hx => by
        have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
        have hd := TVD_hasDerivAt' x hx1
        rw [← TVD_deriv_eq x hx1] at hd
        exact hd)
    have hc1 : 0.85 ≤ c := le_of_lt hc.1
    have hc2 : c ≤ 1.2 := by linarith [hc.2, h2]
    have hb := TVD_deriv_abs_le hc1 hc2
    have hsl : |(TVD t - TVD 0.85) / (t - 0.85)| ≤ 1/182 := hslope ▸ hb
    have hpos : (0:ℝ) < t - 0.85 := by linarith
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hsl
    have h2' : -(1/182 * (t - 0.85)) ≤ TVD t - TVD 0.85 := (abs_le.mp hsl).1
    linarith
  · rw [heq]; ring_nf; norm_num

/-! ## `TVD` is positive everywhere -/

lemma TVD_identity {T : ℝ} (hT : 0 ≤ T) :
    TVD T = (∫ x in Ioi T, gaussianPDFReal 0 1 x ∂volume) - Real.exp (-(T ^ 2)) / 12
      - gaussianPDFReal 0 1 T / (T + 1) := by
  have hsplit := phi_split T
  have hadd := phi_Iic_add T hT
  have hint : (∫ x in (0:ℝ)..T, gaussianPDFReal 0 1 x)
      = 1/2 - ∫ x in Ioi T, gaussianPDFReal 0 1 x := by linarith
  simp only [TVD]
  rw [hint]
  ring

lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1/u := by
  rw [Real.exp_neg, one_div]
  have h1 : u ≤ Real.exp u := by
    have h0 := Real.add_one_le_exp u
    linarith
  exact inv_anti hu h1

lemma TVD_large {T : ℝ} (hT : 1 ≤ T) : -(1/2)/T ≤ TVD T := by
  have hpos : (0:ℝ) < T := by linarith
  rw [TVD_identity (by linarith)]
  have hint : (0:ℝ) ≤ ∫ x in Ioi T, gaussianPDFReal 0 1 x ∂volume :=
    setIntegral_nonneg (μ := (volume : Measure ℝ)) measurableSet_Ioi
      (fun x _ => le_of_lt (phi_pos x))
  have hexp1 : Real.exp (-(T ^ 2)) / 12 ≤ (1/12)/T^2 := by
    have h1 : Real.exp (-(T ^ 2)) ≤ 1/T^2 := by
      have hT2 : (0:ℝ) < T^2 := by positivity
      have h2 : Real.exp (-(T^2)) ≤ 1/(T^2) := exp_neg_le_inv hT2
      calc Real.exp (-(T^2)) ≤ 1/(T^2) := h2
        _ = 1/T^2 := by ring
    calc Real.exp (-(T^2))/12 ≤ (1/T^2)/12 := by linarith
      _ = (1/12)/T^2 := by field_simp
  have hphi1 : gaussianPDFReal 0 1 T / (T + 1) ≤ RR/T := by
    have hRR : (0:ℝ) < RR := by rw [RR]; positivity
    have hexp_le : Real.exp (-(T^2)/2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg T])
    have h1 : gaussianPDFReal 0 1 T ≤ RR := by
      rw [phi_eq]
      nlinarith [hRR, hexp_le, Real.exp_pos (-(T^2)/2)]
    have hT1 : (0:ℝ) < T + 1 := by linarith
    have h3 : 1/(T+1) ≤ 1/T := one_div_le_one_div_of_le hpos (by linarith)
    calc gaussianPDFReal 0 1 T / (T + 1) = gaussianPDFReal 0 1 T * (1/(T+1)) := by ring
      _ ≤ RR * (1/T) := by
          apply mul_le_mul h1 h3 (by positivity) (le_of_lt hRR)
      _ = RR/T := by ring
  have hRRu : RR ≤ 0.398946 := RR_upper
  have h6 : (1/12)/T^2 ≤ (1/12)/T := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < T^2) hpos]
    nlinarith
  have hsum : (1/12 : ℝ) + RR ≤ 1/2 := by linarith
  have h7 : (1/12)/T + RR/T = ((1/12) + RR)/T := by rw [← add_div]
  have h8 : ((1/12) + RR)/T ≤ (1/2)/T := by
    rw [div_le_div_iff₀ hpos hpos]
    nlinarith
  have hgoal : -(1/2)/T = -((1/2)/T) := by ring
  rw [hgoal]
  linarith [hint, hexp1, hphi1, h6, h7, h8]

lemma TVD_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ TVD t := by
  rcases le_or_gt t 0.85 with h1 | h1
  · have h := TVD_anti_Icc (a := t) (b := 0.85) ht (le_refl 0.85) h1
    linarith [TVD_085, h]
  rcases le_or_gt t 1.2 with h2 | h2
  · have hb := TVD_band (le_of_lt h1) h2
    have h3 : (1/182) * (t - 0.85) ≤ (1/182) * (1.2 - 0.85) := by nlinarith
    have h4 : (1/182 : ℝ) * (1.2 - 0.85) ≤ 1/200 := by
      have h5 : (1.2:ℝ) - 0.85 = 0.35 := by norm_num
      rw [h5]; norm_num
    linarith [TVD_085, hb, h3, h4]
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    set T := max t (1/(2*ε)) with hT
    have htT : t ≤ T := le_max_left _ _
    have hT1 : (1:ℝ) ≤ T := le_trans (by linarith) htT
    have hTT : TVD T ≤ TVD t := TVD_anti_Ici (le_of_lt h2) htT
    have hlarge := TVD_large hT1
    have hg2 : -(1/2)/T = -((1/2)/T) := by ring
    rw [hg2] at hlarge
    have hTpos : (0:ℝ) < T := by linarith
    have hTbig : 1/(2*ε) ≤ T := le_max_right _ _
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hmul : ε * (1/(2*ε)) ≤ ε * T := mul_le_mul_of_nonneg_left hTbig (le_of_lt hε)
    have hone : ε * (1/(2*ε)) = 1/2 := by field_simp
    rw [hone] at hmul
    have : (1/2)/T ≤ ε := by
      rw [div_le_iff₀ hTpos]
      linarith
    linarith

end

end SqueezeSense


/-! ### from Solution.lean -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real NNReal

namespace SqueezeSense

noncomputable section

/-- Clause 4 of `lemma_9`: the total variation is at most
`1 - (⅙ e^{-t²} + √(2/π) e^{-t²/2}/(t+1))` with `t = |m₁-m₂|/(2√V)`. -/
theorem clause4 (V : NNReal) (hV : 0 < V) (m₁ m₂ : ℝ) :
    (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
      1 - (1 / 6 * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2) +
        Real.sqrt (2 / Real.pi) * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2 / 2) /
          (|m₁ - m₂| / (2 * Real.sqrt V) + 1)) := by
  have htv := tv_clause1 hV m₁ m₂
  have ht0 : (0:ℝ) ≤ |m₁ - m₂| / (2 * Real.sqrt (V:ℝ)) := by positivity
  have hTVD := TVD_nonneg ht0
  have hiff := clause4_iff (|m₁ - m₂| / (2 * Real.sqrt (V:ℝ)))
  linarith [htv, hTVD, hiff]

/-- `lemma_9` with the platform's verbatim conclusion. -/
theorem lemma_9_proof (V : NNReal) (hV : 0 < V) (m₁ m₂ : ℝ) :
    (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| =
        2 * ∫ x in (0 : ℝ)..(|m₁ - m₂| / (2 * Real.sqrt V)), gaussianPDFReal 0 1 x ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) ∧
      |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) =
        Real.sqrt (2 / Real.pi) * (|m₁ - m₂| / (2 * Real.sqrt V)) ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        1 - (1 / 6 * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2) +
          Real.sqrt (2 / Real.pi) * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2 / 2) /
            (|m₁ - m₂| / (2 * Real.sqrt V) + 1)) :=
  lemma_9_of_clause4 V hV m₁ m₂ (clause4 V hV m₁ m₂)

end

end SqueezeSense

open MeasureTheory ProbabilityTheory Filter Topology in
/-- `SqueezeSense.lemma_9`, namespace-free: an exact restatement of the platform statement. -/
theorem solution (V : NNReal) (hV : 0 < V) (m₁ m₂ : ℝ) :
    (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| =
        2 * ∫ x in (0 : ℝ)..(|m₁ - m₂| / (2 * Real.sqrt V)), gaussianPDFReal 0 1 x ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) ∧
      |m₁ - m₂| / Real.sqrt (2 * Real.pi * V) =
        Real.sqrt (2 / Real.pi) * (|m₁ - m₂| / (2 * Real.sqrt V)) ∧
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal m₁ V x - gaussianPDFReal m₂ V x| ≤
        1 - (1 / 6 * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2) +
          Real.sqrt (2 / Real.pi) * Real.exp (-(|m₁ - m₂| / (2 * Real.sqrt V)) ^ 2 / 2) /
            (|m₁ - m₂| / (2 * Real.sqrt V) + 1)) :=
  SqueezeSense.lemma_9_proof V hV m₁ m₂

