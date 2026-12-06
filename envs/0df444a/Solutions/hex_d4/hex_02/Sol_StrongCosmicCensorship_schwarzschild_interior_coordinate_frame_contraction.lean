-- Prove2me | solution 1 for StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-05T18:09:09.502021+00:00
-- url     : https://prove2.me/submissions/af516ec7-02bd-4aa9-bf52-76b1ed4d4c4f

import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_74.hex_ac.Def_PhyslibSchwarzschildCoordinates
import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates

noncomputable section

open scoped Matrix Topology
open Filter

namespace SCC

/-! ## The coordinate framework of the SCC source (abridged) -/

abbrev Coords := Fin 4 → ℝ

abbrev MetricField := Coords → Matrix (Fin 4) (Fin 4) ℝ

/-- The `a`-th coordinate direction. -/
noncomputable def dir (a : Fin 4) : Coords := Pi.single a 1

/-- The partial derivative `∂ₐ f`, as a Fréchet derivative in the direction `dir a`. -/
noncomputable def pd (a : Fin 4) (f : Coords → ℝ) (x : Coords) : ℝ :=
  fderiv ℝ f x (dir a)

/-- The inverse metric `g^{ab}`. -/
noncomputable def ginv (g : MetricField) (x : Coords) : Matrix (Fin 4) (Fin 4) ℝ := (g x)⁻¹

/-- Christoffel symbols. -/
noncomputable def christoffel (g : MetricField) (a b c : Fin 4) (x : Coords) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 4, ginv g x a d *
    (pd b (fun y => g y d c) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x)

/-! ## Calculus -/

lemma pd_congr {a : Fin 4} {f g : Coords → ℝ} {x : Coords} (h : f =ᶠ[𝓝 x] g) :
    pd a f x = pd a g x := by
  simp only [pd, Filter.EventuallyEq.fderiv_eq h]

lemma pd_neg (a : Fin 4) (f : Coords → ℝ) (x : Coords) :
    pd a (fun y => -(f y)) x = -pd a f x := by
  simp [pd]

lemma pd_const (a : Fin 4) (c : ℝ) (x : Coords) : pd a (fun _ => c) x = 0 := by
  simp [pd]

/-- The partial derivative of a function of the `b`-th coordinate. -/
lemma pd_coord {a b : Fin 4} {f : ℝ → ℝ} {x : Coords}
    (hf : DifferentiableAt ℝ f (x b)) :
    pd a (fun y => f (y b)) x = if a = b then deriv f (x b) else 0 := by
  have hproj : fderiv ℝ (fun y : Coords => y b) x
      = (ContinuousLinearMap.proj b : Coords →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.proj b : Coords →L[ℝ] ℝ).hasFDerivAt (x := x)).fderiv
  have hfd : fderiv ℝ (fun y : Coords => f (y b)) x
      = (fderiv ℝ f (x b)).comp (ContinuousLinearMap.proj b) := by
    have h1 := fderiv_comp (g := f) (f := fun y : Coords => y b) (x := x) hf (by fun_prop)
    rw [hproj] at h1
    exact h1
  rw [pd, hfd, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.proj_apply, dir, Pi.single_apply]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- The product rule for `pd`. -/
lemma pd_mul {a : Fin 4} {u v : Coords → ℝ} {x : Coords}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pd a (u * v) x = pd a u x * v x + u x * pd a v x := by
  have h := (hu.hasFDerivAt).mul (hv.hasFDerivAt)
  have hfd : fderiv ℝ (u * v) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x := h.fderiv
  rw [pd, hfd]
  simp only [add_apply, smul_apply, smul_eq_mul, pd]
  ring

/-! ## The Schwarzschild chart -/

/-- The lapse `f(r) = 1 - 2M/r`. -/
noncomputable def lapse (M r : ℝ) : ℝ := 1 - 2 * M / r

/-- The Schwarzschild metric `diag(-f, f⁻¹, r², r² sin²θ)`. -/
noncomputable def schwarzschild (M : ℝ) : MetricField := fun x =>
  Matrix.diagonal ![-(lapse M (x 1)), (lapse M (x 1))⁻¹, (x 1) ^ 2,
    (x 1) ^ 2 * Real.sin (x 2) ^ 2]

lemma schwarzschild_apply (M : ℝ) (x : Coords) (c d : Fin 4) :
    schwarzschild M x c d =
      if c = d then
        (![-(lapse M (x 1)), (lapse M (x 1))⁻¹, (x 1) ^ 2,
          (x 1) ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) c
      else 0 := by
  simp [schwarzschild, Matrix.diagonal_apply]

lemma hasDerivAt_lapse {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lapse M) (2 * M / r ^ 2) r := by
  have h := (hasDerivAt_const (x := r) (c := 2 * M)).div (hasDerivAt_id r) hr
  have hfun : ((fun _ : ℝ => 2 * M) / id) = fun s : ℝ => 2 * M / s := by
    funext s
    simp
  rw [hfun] at h
  have hval : (0 * id r - 2 * M * 1) / id r ^ 2 = -(2 * M / r ^ 2) := by
    simp only [id, zero_mul, zero_sub, mul_one, div_eq_mul_inv]
    ring
  rw [hval] at h
  have h2 := (hasDerivAt_const (x := r) (c := (1 : ℝ))).sub h
  have hfun2 : ((fun _ : ℝ => (1 : ℝ)) - fun s : ℝ => 2 * M / s)
      = fun s : ℝ => 1 - 2 * M / s := by
    funext s
    simp
  rw [hfun2] at h2
  have hval2 : 0 - -(2 * M / r ^ 2) = 2 * M / r ^ 2 := by ring
  rw [hval2] at h2
  exact h2

lemma differentiableAt_lapse {M r : ℝ} (hr : r ≠ 0) : DifferentiableAt ℝ (lapse M) r :=
  (hasDerivAt_lapse hr).differentiableAt

lemma hasDerivAt_lapse_inv {M r : ℝ} (hr : r ≠ 0) (hf : lapse M r ≠ 0) :
    HasDerivAt (fun s => (lapse M s)⁻¹) (-(2 * M / r ^ 2) / (lapse M r) ^ 2) r := by
  have h := (hasDerivAt_lapse hr).inv hf
  have hfun : (lapse M)⁻¹ = fun s => (lapse M s)⁻¹ := by
    funext s
    rfl
  rw [hfun] at h
  exact h

lemma differentiableAt_lapse_inv {M r : ℝ} (hr : r ≠ 0) (hf : lapse M r ≠ 0) :
    DifferentiableAt ℝ (fun s => (lapse M s)⁻¹) r :=
  (hasDerivAt_lapse_inv hr hf).differentiableAt

lemma hasDerivAt_sq (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
  have h := (hasDerivAt_id s).pow 2
  have hfun : (id ^ 2 : ℝ → ℝ) = fun t : ℝ => t ^ 2 := by
    funext t
    simp
  rw [hfun] at h
  simpa only [id_eq, pow_one, mul_one, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl] using h

lemma hasDerivAt_sin_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin s * Real.cos s) s := by
  have h := (Real.hasDerivAt_sin (x := s)).pow 2
  have hval : ((2 : ℕ) : ℝ) * Real.sin s ^ (2 - 1) * Real.cos s
      = 2 * Real.sin s * Real.cos s := by
    norm_num
  rw [hval] at h
  exact h

/-- The entries of the Schwarzschild metric, as a vector. -/
noncomputable def schMetricVec (M : ℝ) (x : Coords) : Fin 4 → ℝ :=
  ![-(lapse M (x 1)), (lapse M (x 1))⁻¹, (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

lemma schwarzschild_eq_diagonal (M : ℝ) (x : Coords) :
    schwarzschild M x = Matrix.diagonal (schMetricVec M x) := rfl

lemma schMetricVec_ne_zero (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ∀ i : Fin 4, schMetricVec M x i ≠ 0 := by
  intro i
  fin_cases i <;> simp [schMetricVec, hr, hf, hs]

/-- The inverse metric of the Schwarzschild chart. -/
lemma ginv_schwarzschild (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ginv (schwarzschild M) x = Matrix.diagonal fun i => (schMetricVec M x i)⁻¹ := by
  rw [ginv, schwarzschild_eq_diagonal]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simpa [Pi.mul_apply] using mul_inv_cancel₀ (schMetricVec_ne_zero M x hr hf hs i)
  · simp [hij]

/-- The entries of the inverse metric of the Schwarzschild chart. -/
lemma ginv_schwarzschild_apply (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (a d : Fin 4) :
    ginv (schwarzschild M) x a d = if a = d then (schMetricVec M x a)⁻¹ else 0 := by
  rw [ginv_schwarzschild M x hr hf hs, Matrix.diagonal_apply]

/-- Derivative of the `(0,0)` entry along a coordinate direction. -/
lemma pd_schwarzschild_00 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (b : Fin 4) :
    pd b (fun y => schwarzschild M y 0 0) x =
      if b = 1 then -(2 * M / (x 1) ^ 2) else 0 := by
  have hfun : (fun y => schwarzschild M y 0 0) = fun y => -lapse M (y 1) := by
    funext y
    simp [schwarzschild]
  rw [hfun, pd_coord (a := b) (b := 1) (f := fun s => -lapse M s)
    ((differentiableAt_lapse (M := M) hr).neg)]
  by_cases hb : b = 1
  · subst hb
    simp [(hasDerivAt_lapse (M := M) hr).deriv]
  · simp [hb]

/-- Derivative of the `(1,1)` entry along a coordinate direction. -/
lemma pd_schwarzschild_11 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (b : Fin 4) :
    pd b (fun y => schwarzschild M y 1 1) x =
      if b = 1 then -(2 * M / (x 1) ^ 2) / (lapse M (x 1)) ^ 2 else 0 := by
  have hfun : (fun y => schwarzschild M y 1 1) = fun y => (lapse M (y 1))⁻¹ := by
    funext y
    simp [schwarzschild]
  rw [hfun, pd_coord (a := b) (b := 1) (f := fun s => (lapse M s)⁻¹)
    (differentiableAt_lapse_inv hr hf)]
  by_cases hb : b = 1
  · subst hb
    simp [(hasDerivAt_lapse_inv (M := M) hr hf).deriv]
  · simp [hb]

/-- Derivative of the `(2,2)` entry along a coordinate direction. -/
lemma pd_schwarzschild_22 (M : ℝ) (x : Coords) (b : Fin 4) :
    pd b (fun y => schwarzschild M y 2 2) x =
      if b = 1 then 2 * (x 1) else 0 := by
  have hfun : (fun y => schwarzschild M y 2 2) = fun y => (y 1) ^ 2 := by
    funext y
    simp [schwarzschild]
  rw [hfun, pd_coord (a := b) (b := 1) (f := fun s : ℝ => s ^ 2) (by fun_prop)]
  by_cases hb : b = 1
  · subst hb
    simp [(hasDerivAt_sq (x 1)).deriv]
  · simp [hb]

/-- Derivative of the `(3,3)` entry along a coordinate direction. -/
lemma pd_schwarzschild_33 (M : ℝ) (x : Coords) (b : Fin 4) :
    pd b (fun y => schwarzschild M y 3 3) x =
      if b = 1 then 2 * (x 1) * Real.sin (x 2) ^ 2
      else if b = 2 then (x 1) ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0 := by
  have hfun : (fun y => schwarzschild M y 3 3) =
      (fun y : Coords => (y 1) ^ 2) * fun y : Coords => Real.sin (y 2) ^ 2 := by
    funext y
    simp [schwarzschild]
  have h1 : pd b (fun y : Coords => (y 1) ^ 2) x = if b = 1 then 2 * (x 1) else 0 := by
    rw [pd_coord (a := b) (b := 1) (f := fun s : ℝ => s ^ 2) (by fun_prop)]
    by_cases hb : b = 1
    · subst hb
      simp [(hasDerivAt_sq (x 1)).deriv]
    · simp [hb]
  have h2 : pd b (fun y : Coords => Real.sin (y 2) ^ 2) x =
      if b = 2 then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
    rw [pd_coord (a := b) (b := 2) (f := fun s : ℝ => Real.sin s ^ 2) (by fun_prop)]
    by_cases hb : b = 2
    · subst hb
      simp [(hasDerivAt_sin_sq (x 2)).deriv]
    · simp [hb]
  rw [hfun, pd_mul (by fun_prop) (by fun_prop), h1, h2]
  by_cases hb1 : b = 1
  · subst hb1
    simp
  · by_cases hb2 : b = 2
    · subst hb2
      simp
    · simp [hb1, hb2]

/-- The partial derivatives of all chart entries, as a single `if`-valued table. -/
lemma pd_schwarzschild_apply (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (c d : Fin 4) (b : Fin 4) :
    pd b (fun y => schwarzschild M y d c) x =
      if c = d then
        (if c = 0 then (if b = 1 then -(2 * M / (x 1) ^ 2) else 0)
         else if c = 1 then
           (if b = 1 then -(2 * M / (x 1) ^ 2) / (lapse M (x 1)) ^ 2 else 0)
         else if c = 2 then (if b = 1 then 2 * (x 1) else 0)
         else (if b = 1 then 2 * (x 1) * Real.sin (x 2) ^ 2
               else if b = 2 then (x 1) ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0))
      else 0 := by
  by_cases hcd : c = d
  · subst hcd
    fin_cases c
    · simpa using pd_schwarzschild_00 M x hr b
    · simpa using pd_schwarzschild_11 M x hr hf b
    · simpa using pd_schwarzschild_22 M x b
    · simpa using pd_schwarzschild_33 M x b
  · have hfun : (fun y => schwarzschild M y d c) = fun _ => (0 : ℝ) := by
      funext y
      simp [schwarzschild, Ne.symm hcd]
    rw [hfun, pd_const, if_neg hcd]

/-- The Christoffel symbol of the Schwarzschild chart, with the sum over the
inverse-metric index collapsed. -/
lemma christoffel_apply (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (a b c : Fin 4) :
    christoffel (schwarzschild M) a b c x =
      (1 / 2 : ℝ) * (schMetricVec M x a)⁻¹ *
        (pd b (fun y => schwarzschild M y a c) x
          + pd c (fun y => schwarzschild M y b a) x
          - pd a (fun y => schwarzschild M y b c) x) := by
  rw [christoffel, Finset.sum_eq_single a]
  · simp [ginv_schwarzschild_apply M x hr hf hs]
    ring
  · intro d _ hd
    simp [ginv_schwarzschild_apply M x hr hf hs, Ne.symm hd]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The Christoffel symbols of the Schwarzschild chart, as a table. -/
noncomputable def gamma (M : ℝ) (a b c : Fin 4) (x : Coords) : ℝ :=
  if a = 0 then
    (if (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) then M / ((x 1) ^ 2 * lapse M (x 1)) else 0)
  else if a = 1 then
    (if b = 0 ∧ c = 0 then M * lapse M (x 1) / (x 1) ^ 2
     else if b = 1 ∧ c = 1 then -(M / ((x 1) ^ 2 * lapse M (x 1)))
     else if b = 2 ∧ c = 2 then -((x 1) * lapse M (x 1))
     else if b = 3 ∧ c = 3 then -((x 1) * lapse M (x 1)) * Real.sin (x 2) ^ 2
     else 0)
  else if a = 2 then
    (if (b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1) then 1 / (x 1)
     else if b = 3 ∧ c = 3 then -(Real.sin (x 2) * Real.cos (x 2))
     else 0)
  else
    (if (b = 1 ∧ c = 3) ∨ (b = 3 ∧ c = 1) then 1 / (x 1)
     else if (b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2) then Real.cos (x 2) / Real.sin (x 2)
     else 0)

/-- The Christoffel table of the Schwarzschild chart. -/
lemma christoffel_eq_gamma (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (a b c : Fin 4) :
    christoffel (schwarzschild M) a b c x = gamma M a b c x := by
  rw [christoffel_apply M x hr hf hs]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [gamma, schMetricVec, pd_schwarzschild_apply M x hr hf] <;>
    field_simp

/-- The Christoffel table holds on a neighbourhood where the chart is regular. -/
lemma christoffel_eventually (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (a b c : Fin 4) :
    christoffel (schwarzschild M) a b c =ᶠ[𝓝 x] gamma M a b c := by
  have h1 : ∀ᶠ y : Coords in 𝓝 x, y 1 ≠ 0 :=
    (continuous_apply 1).continuousAt.eventually_ne hr
  have h2 : ∀ᶠ y : Coords in 𝓝 x, lapse M (y 1) ≠ 0 := by
    have hc : ContinuousAt (fun y : Coords => lapse M (y 1)) x :=
      ContinuousAt.comp (f := fun y : Coords => y 1) (x := x)
        (hasDerivAt_lapse (M := M) hr).continuousAt (continuous_apply 1).continuousAt
    exact hc.eventually_ne hf
  have h3 : ∀ᶠ y : Coords in 𝓝 x, Real.sin (y 2) ≠ 0 :=
    (Real.continuous_sin.comp (continuous_apply 2)).continuousAt.eventually_ne hs
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact christoffel_eq_gamma M y hy1 hy2 hy3 a b c

/-- The derivatives of the Christoffel symbols are those of the table. -/
lemma pd_christoffel_eq (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (a b c d : Fin 4) :
    pd c (christoffel (schwarzschild M) a d b) x = pd c (gamma M a d b) x :=
  pd_congr (christoffel_eventually M x hr hf hs a d b)

/-! ## Derivatives of the table entries -/

/-- Derivative of `r ↦ -r f(r)`. -/
lemma hasDerivAt_rf {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => -(s * lapse M s)) (-1) r := by
  have h := ((hasDerivAt_id r).mul (hasDerivAt_lapse (M := M) hr)).neg
  have hval : -(1 * lapse M r + id r * (2 * M / r ^ 2)) = (-1 : ℝ) := by
    simp only [id_eq]
    have h1 : r * (2 * M / r ^ 2) = 2 * M / r := by field_simp
    rw [h1]
    simp only [lapse]
    field_simp
    ring
  rw [hval] at h
  exact h

/-- Derivative of `r ↦ M/(r² f(r))`. -/
lemma hasDerivAt_A {M r : ℝ} (hr : r ≠ 0) (hf : lapse M r ≠ 0) :
    HasDerivAt (fun s : ℝ => M / (s ^ 2 * lapse M s))
      (-2 * M * (r - M) / (r ^ 2 * lapse M r) ^ 2) r := by
  have hden : HasDerivAt (fun s : ℝ => s ^ 2 * lapse M s)
      (2 * r * lapse M r + r ^ 2 * (2 * M / r ^ 2)) r :=
    (hasDerivAt_sq r).mul (hasDerivAt_lapse (M := M) hr)
  have hne : r ^ 2 * lapse M r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) hf
  have h := (hasDerivAt_const (x := r) (c := M)).div hden hne
  have hval : (0 * (r ^ 2 * lapse M r) - M * (2 * r * lapse M r + r ^ 2 * (2 * M / r ^ 2)))
      / (r ^ 2 * lapse M r) ^ 2 = -2 * M * (r - M) / (r ^ 2 * lapse M r) ^ 2 := by
    have h1 : r ^ 2 * (2 * M / r ^ 2) = 2 * M := by field_simp
    rw [h1]
    simp only [lapse]
    field_simp
    ring
  rw [hval] at h
  have hfun : ((fun _ : ℝ => M) / fun s : ℝ => s ^ 2 * lapse M s)
      = fun s : ℝ => M / (s ^ 2 * lapse M s) := by
    funext s
    simp
  rw [hfun] at h
  exact h

/-- Derivative of `r ↦ M f(r)/r²`. -/
lemma hasDerivAt_B {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => M * lapse M s / s ^ 2) (2 * M * (3 * M - r) / r ^ 4) r := by
  have hnum : HasDerivAt (fun s : ℝ => M * lapse M s) (M * (2 * M / r ^ 2)) r := by
    have h := (hasDerivAt_const (x := r) (c := M)).mul (hasDerivAt_lapse (M := M) hr)
    have hval : 0 * lapse M r + M * (2 * M / r ^ 2) = M * (2 * M / r ^ 2) := by ring
    rw [hval] at h
    exact h
  have hden : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := hasDerivAt_sq r
  have h := hnum.div hden (pow_ne_zero 2 hr)
  have hval : (M * (2 * M / r ^ 2) * r ^ 2 - M * lapse M r * (2 * r)) / (r ^ 2) ^ 2
      = 2 * M * (3 * M - r) / r ^ 4 := by
    have h1 : M * (2 * M / r ^ 2) * r ^ 2 = 2 * M ^ 2 := by field_simp
    rw [h1]
    simp only [lapse]
    field_simp
    ring
  rw [hval] at h
  have hfun : ((fun s : ℝ => M * lapse M s) / fun s : ℝ => s ^ 2)
      = fun s : ℝ => M * lapse M s / s ^ 2 := by
    funext s
    simp
  rw [hfun] at h
  exact h

/-- Derivative of `r ↦ 1/r`. -/
lemma hasDerivAt_inv_one {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / s) (-(1 / r ^ 2)) r := by
  have h := hasDerivAt_inv (x := r) hr
  have hval : (-(r ^ 2)⁻¹) = -(1 / r ^ 2) := by
    field_simp
  rw [hval] at h
  simpa [one_div] using h

/-- Derivative of `θ ↦ -sin θ cos θ`. -/
lemma hasDerivAt_sincos (s : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.sin t * Real.cos t))
      (Real.sin s ^ 2 - Real.cos s ^ 2) s := by
  have h := ((Real.hasDerivAt_sin (x := s)).mul (Real.hasDerivAt_cos (x := s))).neg
  have hfun : -((Real.sin) * Real.cos) = fun t : ℝ => -(Real.sin t * Real.cos t) := by
    funext t
    simp
  rw [hfun] at h
  have hval : -(Real.cos s * Real.cos s + Real.sin s * -Real.sin s)
      = Real.sin s ^ 2 - Real.cos s ^ 2 := by
    ring
  rw [hval] at h
  exact h

/-- Derivative of `θ ↦ cos θ / sin θ`. -/
lemma hasDerivAt_cot {s : ℝ} (hs : Real.sin s ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin s ^ 2)) s := by
  have h := (Real.hasDerivAt_cos (x := s)).div (Real.hasDerivAt_sin (x := s)) hs
  have hval : (-Real.sin s * Real.sin s - Real.cos s * Real.cos s) / Real.sin s ^ 2
      = -(1 / Real.sin s ^ 2) := by
    have h1 : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
    field_simp
    linarith
  rw [hval] at h
  exact h

/-- Derivative of `θ ↦ sin² θ`. -/
lemma hasDerivAt_sin_pow_two (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin s * Real.cos s) s :=
  hasDerivAt_sin_sq s

/-! ## Derivatives of the table entries along the coordinates -/

lemma pd_gamma_A (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => M / ((y 1) ^ 2 * lapse M (y 1))) x =
      if c = 1 then -2 * M * (x 1 - M) / ((x 1) ^ 2 * lapse M (x 1)) ^ 2 else 0 := by
  rw [pd_coord (a := c) (b := 1) (f := fun s : ℝ => M / (s ^ 2 * lapse M s))
    (hasDerivAt_A hr hf).differentiableAt]
  by_cases hc : c = 1
  · subst hc
    simp [(hasDerivAt_A hr hf).deriv]
  · simp [hc]

lemma pd_gamma_negA (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (c : Fin 4) :
    pd c (fun y : Coords => -(M / ((y 1) ^ 2 * lapse M (y 1)))) x =
      if c = 1 then 2 * M * (x 1 - M) / ((x 1) ^ 2 * lapse M (x 1)) ^ 2 else 0 := by
  rw [pd_neg, pd_gamma_A M x hr hf c]
  by_cases hc : c = 1
  · subst hc
    simp
    ring
  · simp [hc]

lemma pd_gamma_B (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => M * lapse M (y 1) / (y 1) ^ 2) x =
      if c = 1 then 2 * M * (3 * M - x 1) / (x 1) ^ 4 else 0 := by
  rw [pd_coord (a := c) (b := 1) (f := fun s : ℝ => M * lapse M s / s ^ 2)
    (hasDerivAt_B hr).differentiableAt]
  by_cases hc : c = 1
  · subst hc
    simp [(hasDerivAt_B hr).deriv]
  · simp [hc]

lemma pd_gamma_rf (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => -((y 1) * lapse M (y 1))) x = if c = 1 then -1 else 0 := by
  rw [pd_coord (a := c) (b := 1) (f := fun s : ℝ => -(s * lapse M s))
    (hasDerivAt_rf hr).differentiableAt]
  by_cases hc : c = 1
  · subst hc
    simp [(hasDerivAt_rf hr).deriv]
  · simp [hc]

/-- Differentiability of a function of one coordinate, from differentiability of the
one-variable function. -/
lemma differentiableAt_comp_coord {a : Fin 4} {f : ℝ → ℝ} {x : Coords}
    (hf : DifferentiableAt ℝ f (x a)) : DifferentiableAt ℝ (fun y : Coords => f (y a)) x :=
  DifferentiableAt.comp (f := fun y : Coords => y a) (x := x) hf (by fun_prop)

lemma pd_gamma_E (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => -(y 1 * lapse M (y 1) * Real.sin (y 2) ^ 2)) x =
      if c = 1 then -Real.sin (x 2) ^ 2
      else if c = 2 then -((x 1) * lapse M (x 1)) * (2 * Real.sin (x 2) * Real.cos (x 2))
      else 0 := by
  have hfun : (fun y : Coords => -(y 1 * lapse M (y 1) * Real.sin (y 2) ^ 2))
      = (fun y : Coords => -((y 1) * lapse M (y 1))) * fun y : Coords => Real.sin (y 2) ^ 2 := by
    funext y
    simp only [Pi.mul_apply]
    ring
  rw [hfun, pd_mul (u := fun y : Coords => -((y 1) * lapse M (y 1)))
    (v := fun y : Coords => Real.sin (y 2) ^ 2)
    (differentiableAt_comp_coord (hasDerivAt_rf (M := M) hr).differentiableAt)
    (differentiableAt_comp_coord (show DifferentiableAt ℝ (fun s : ℝ => Real.sin s ^ 2) (x 2) by fun_prop)),
    pd_gamma_rf M x hr c,
    pd_coord (a := c) (b := 2) (f := fun s : ℝ => Real.sin s ^ 2) (by fun_prop)]
  by_cases h1 : c = 1
  · subst h1
    by_cases h21 : (1 : Fin 4) = 2
    · exact absurd h21 (by decide)
    · simp [h21]
  · by_cases h2 : c = 2
    · subst h2
      simp [h1, (hasDerivAt_sin_sq (x 2)).deriv]
    · simp [h1, h2]

lemma pd_gamma_F (_M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => 1 / (y 1)) x = if c = 1 then -(1 / (x 1) ^ 2) else 0 := by
  rw [pd_coord (a := c) (b := 1) (f := fun s : ℝ => 1 / s) (hasDerivAt_inv_one hr).differentiableAt]
  by_cases hc : c = 1
  · subst hc
    simp
  · simp [hc]

lemma pd_gamma_Finv (_M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => (y 1)⁻¹) x = if c = 1 then -((x 1) ^ 2)⁻¹ else 0 := by
  rw [pd_coord (a := c) (b := 1) (f := fun s : ℝ => s⁻¹) (hasDerivAt_inv hr).differentiableAt]
  by_cases hc : c = 1
  · subst hc
    simp
  · simp [hc]

lemma pd_gamma_G (_M : ℝ) (x : Coords) (c : Fin 4) :
    pd c (fun y : Coords => -(Real.sin (y 2) * Real.cos (y 2))) x =
      if c = 2 then Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 else 0 := by
  rw [pd_coord (a := c) (b := 2) (f := fun s : ℝ => -(Real.sin s * Real.cos s))
    (hasDerivAt_sincos (x 2)).differentiableAt]
  by_cases hc : c = 2
  · subst hc
    simp [(hasDerivAt_sincos (x 2)).deriv]
  · simp [hc]

lemma pd_gamma_H (_M : ℝ) (x : Coords) (hs : Real.sin (x 2) ≠ 0) (c : Fin 4) :
    pd c (fun y : Coords => Real.cos (y 2) / Real.sin (y 2)) x =
      if c = 2 then -(1 / Real.sin (x 2) ^ 2) else 0 := by
  rw [pd_coord (a := c) (b := 2) (f := fun s : ℝ => Real.cos s / Real.sin s)
    (hasDerivAt_cot hs).differentiableAt]
  by_cases hc : c = 2
  · subst hc
    simp [(hasDerivAt_cot hs).deriv]
  · simp [hc]

/-- `r - 2M ≠ 0` wherever the lapse does not vanish. -/
lemma sub_two_mul_ne_zero {M r : ℝ} (hr : r ≠ 0) (hf : lapse M r ≠ 0) : r - 2 * M ≠ 0 := by
  intro h
  have hM : M ≠ 0 := by
    intro hM
    apply hr
    have : r = 2 * M := by linarith
    rw [this, hM]
    ring
  apply hf
  have hx : r = 2 * M := by linarith
  rw [hx]
  simp only [lapse]
  field_simp
  norm_num

/-- The Riemann tensor `Rᵃ_{bcd} = ∂_c Γᵃ_{db} - ∂_d Γᵃ_{cb} + Γᵃ_{ce} Γᵉ_{db} - Γᵃ_{de} Γᵉ_{cb}`. -/
noncomputable def riemann (g : MetricField) (a b c d : Fin 4) (x : Coords) : ℝ :=
  pd c (christoffel g a d b) x - pd d (christoffel g a c b) x
    + (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
    - (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)

/-- The fully lowered Riemann tensor `R_{abcd} = g_{ae} Rᵉ_{bcd}`. -/
noncomputable def riemannLower (g : MetricField) (a b c d : Fin 4) (x : Coords) : ℝ :=
  ∑ e : Fin 4, g x a e * riemann g e b c d x

/-- The `R^t{}_{rtr}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_0_1_0_1 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 0 1 0 1 x = 2 * M / ((x 1) ^ 3 * lapse M (x 1)) := by
  have hz : pd 0 (gamma M 0 1 1) x = 0 := by
    rw [show gamma M 0 1 1 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have ha : pd 1 (gamma M 0 0 1) x
      = -2 * M * (x 1 - M) / ((x 1) ^ 2 * lapse M (x 1)) ^ 2 := by
    rw [show gamma M 0 0 1 = fun y : Coords => M / ((y 1) ^ 2 * lapse M (y 1)) from by
      funext y
      simp [gamma]]
    exact pd_gamma_A M x hr hf 1
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 0 1 0 1, pd_christoffel_eq M x hr hf hs 0 1 1 0,
    hz, ha, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  ring

/-- The `R^t{}_{θtθ}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_0_2_0_2 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 0 2 0 2 x = -(M / (x 1)) := by
  have hz1 : pd 0 (gamma M 0 2 2) x = 0 := by
    rw [show gamma M 0 2 2 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hz2 : pd 2 (gamma M 0 0 2) x = 0 := by
    rw [show gamma M 0 0 2 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hf' : 1 - 2 * M / (x 1) ≠ 0 := hf
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 0 2 0 2, pd_christoffel_eq M x hr hf hs 0 2 2 0,
    hz1, hz2, Fin.sum_univ_four, Fin.sum_univ_four]
  have hd : -(M * 2) + x 1 ≠ 0 := by
    intro h
    exact hrM (by linarith)
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  have hd2 : x 1 - M * 2 ≠ 0 := by
    intro h
    exact hrM (by linarith)
  rw [mul_div_assoc, div_self hd2, mul_one]

/-- A second rational identity behind the `r`-type components. -/
lemma mul_sub_inv' {M r : ℝ} (hd : r - 2 * M ≠ 0) :
    r * M * (r - 2 * M)⁻¹ - M * 2 - M ^ 2 * (r - 2 * M)⁻¹ * 2 = -M := by
  have h1 : M * r - M ^ 2 * 2 = M * (r - 2 * M) := by ring
  have h2 : r * M * (r - 2 * M)⁻¹ - M * 2 - M ^ 2 * (r - 2 * M)⁻¹ * 2
      = (M * r - M ^ 2 * 2) * (r - 2 * M)⁻¹ - M * 2 := by ring
  rw [h2, h1, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  ring

/-- The rational identity behind the `r`-type components. -/
lemma mul_sub_inv {M r : ℝ} (hd : r - 2 * M ≠ 0) :
    M * r * (r - 2 * M)⁻¹ - M ^ 2 * (r - 2 * M)⁻¹ * 2 = M := by
  have h1 : M * r - M ^ 2 * 2 = M * (r - 2 * M) := by ring
  have h2 : M * r * (r - 2 * M)⁻¹ - M ^ 2 * (r - 2 * M)⁻¹ * 2
      = (M * r - M ^ 2 * 2) * (r - 2 * M)⁻¹ := by ring
  rw [h2, h1, mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-! ## Identification of the table entries as functions -/

lemma gamma_001 (M : ℝ) :
    gamma M 0 0 1 = fun y : Coords => M / ((y 1) ^ 2 * lapse M (y 1)) := by
  funext y
  simp [gamma]

lemma gamma_010 (M : ℝ) :
    gamma M 0 1 0 = fun y : Coords => M / ((y 1) ^ 2 * lapse M (y 1)) := by
  funext y
  simp [gamma]

lemma gamma_100 (M : ℝ) :
    gamma M 1 0 0 = fun y : Coords => M * lapse M (y 1) / (y 1) ^ 2 := by
  funext y
  simp [gamma]

lemma gamma_122 (M : ℝ) :
    gamma M 1 2 2 = fun y : Coords => -((y 1) * lapse M (y 1)) := by
  funext y
  simp [gamma]

lemma gamma_133 (M : ℝ) :
    gamma M 1 3 3 = fun y : Coords => -(y 1 * lapse M (y 1) * Real.sin (y 2) ^ 2) := by
  funext y
  simp [gamma]

lemma gamma_212 (M : ℝ) : gamma M 2 1 2 = fun y : Coords => 1 / (y 1) := by
  funext y
  simp [gamma]

lemma gamma_233 (M : ℝ) :
    gamma M 2 3 3 = fun y : Coords => -(Real.sin (y 2) * Real.cos (y 2)) := by
  funext y
  simp [gamma]

lemma gamma_313 (M : ℝ) : gamma M 3 1 3 = fun y : Coords => 1 / (y 1) := by
  funext y
  simp [gamma]

lemma gamma_323 (M : ℝ) :
    gamma M 3 2 3 = fun y : Coords => Real.cos (y 2) / Real.sin (y 2) := by
  funext y
  simp [gamma]

/-- The `R^t{}_{φtφ}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_0_3_0_3 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 0 3 0 3 x = -(M * Real.sin (x 2) ^ 2 / (x 1)) := by
  have hz1 : pd 0 (gamma M 0 3 3) x = 0 := by
    rw [show gamma M 0 3 3 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hz2 : pd 3 (gamma M 0 0 3) x = 0 := by
    rw [show gamma M 0 0 3 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 0 3 0 3, pd_christoffel_eq M x hr hf hs 0 3 3 0,
    hz1, hz2, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  have hd2 : x 1 - M * 2 ≠ 0 := by
    intro h
    exact hrM (by linarith)
  rw [mul_div_assoc, div_self hd2, mul_one]

/-- The `R^r{}_{θrθ}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_1_2_1_2 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 1 2 1 2 x = -(M / (x 1)) := by
  have hz : pd 2 (gamma M 1 1 2) x = 0 := by
    rw [show gamma M 1 1 2 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 1 2 2 1, pd_christoffel_eq M x hr hf hs 1 2 1 2, hz,
    gamma_122 M]
  have hpd : pd 1 (fun y : Coords => -((y 1) * lapse M (y 1))) x = -1 := pd_gamma_rf M x hr 1
  rw [hpd, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  rw [mul_div_assoc]
  have hd2 : x 1 - M * 2 ≠ 0 := by
    intro h
    exact hrM (by linarith)
  rw [div_self hd2, mul_one]
  ring

/-- The `R^r{}_{φrφ}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_1_3_1_3 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 1 3 1 3 x = -(M * Real.sin (x 2) ^ 2 / (x 1)) := by
  have hz : pd 3 (gamma M 1 1 3) x = 0 := by
    rw [show gamma M 1 1 3 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 1 3 3 1, pd_christoffel_eq M x hr hf hs 1 3 1 3, hz,
    gamma_133 M]
  have hpd : pd 1 (fun y : Coords => -(y 1 * lapse M (y 1) * Real.sin (y 2) ^ 2)) x
      = -Real.sin (x 2) ^ 2 := pd_gamma_E M x hr 1
  rw [hpd, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  rw [mul_div_assoc]
  have hd2 : x 1 - M * 2 ≠ 0 := by
    intro h
    exact hrM (by linarith)
  rw [div_self hd2, mul_one]
  ring

/-- The `R^θ{}_{φθφ}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_2_3_2_3 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 2 3 2 3 x = 2 * M * Real.sin (x 2) ^ 2 / (x 1) := by
  have hz : pd 3 (gamma M 2 2 3) x = 0 := by
    rw [show gamma M 2 2 3 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  rw [riemann, pd_christoffel_eq M x hr hf hs 2 3 2 3, pd_christoffel_eq M x hr hf hs 2 3 3 2,
    gamma_233 M, hz]
  have hpd1 : pd 2 (fun y : Coords => -(Real.sin (y 2) * Real.cos (y 2))) x
      = Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := pd_gamma_G M x 2
  rw [hpd1, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  ring

/-- With a diagonal metric the lowered Riemann tensor is a single product. -/
lemma riemannLower_schwarzschild (M : ℝ) (x : Coords) (a b c d : Fin 4) :
    riemannLower (schwarzschild M) a b c d x
      = schMetricVec M x a * riemann (schwarzschild M) a b c d x := by
  rw [riemannLower, Finset.sum_eq_single a]
  · simp [schwarzschild_eq_diagonal]
  · intro e _ he
    have hae : a ≠ e := Ne.symm he
    simp [schwarzschild_eq_diagonal, hae]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- `R_{trtr}` of the chart. -/
lemma riemannLower_0101 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 0 1 0 1 x = -2 * M / (x 1) ^ 3 := by
  rw [riemannLower_schwarzschild, riemann_0_1_0_1 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{tθtθ}` of the chart. -/
lemma riemannLower_0202 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 0 2 0 2 x = M * lapse M (x 1) / (x 1) := by
  rw [riemannLower_schwarzschild, riemann_0_2_0_2 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{tφtφ}` of the chart. -/
lemma riemannLower_0303 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 0 3 0 3 x
      = M * lapse M (x 1) * Real.sin (x 2) ^ 2 / (x 1) := by
  rw [riemannLower_schwarzschild, riemann_0_3_0_3 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{rθrθ}` of the chart. -/
lemma riemannLower_1212 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 1 2 1 2 x = -M / (x 1 * lapse M (x 1)) := by
  rw [riemannLower_schwarzschild, riemann_1_2_1_2 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{rφrφ}` of the chart. -/
lemma riemannLower_1313 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 1 3 1 3 x
      = -(M * Real.sin (x 2) ^ 2 / (x 1 * lapse M (x 1))) := by
  rw [riemannLower_schwarzschild, riemann_1_3_1_3 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{θφθφ}` of the chart. -/
lemma riemannLower_2323 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 2 3 2 3 x = 2 * M * (x 1) * Real.sin (x 2) ^ 2 := by
  rw [riemannLower_schwarzschild, riemann_2_3_2_3 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- Antisymmetry of the Riemann tensor in its last two indices. -/
lemma riemann_antisymm {g : MetricField} {a b c d : Fin 4} {x : Coords} :
    riemann g a b d c x = -riemann g a b c d x := by
  rw [riemann, riemann]
  ring

/-! ## Every entry of the table as a function -/

lemma gamma_z_0_0_0 (M : ℝ) :
    gamma M 0 0 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_0_0_1 (M : ℝ) :
    gamma M 0 0 1 = fun y : Coords => M / ((y 1) ^ 2 * lapse M (y 1)) := by
  funext y
  simp [gamma]

lemma gamma_z_0_0_2 (M : ℝ) :
    gamma M 0 0 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_0_3 (M : ℝ) :
    gamma M 0 0 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_0_1_0 (M : ℝ) :
    gamma M 0 1 0 = fun y : Coords => M / ((y 1) ^ 2 * lapse M (y 1)) := by
  funext y
  simp [gamma]

lemma gamma_z_0_1_1 (M : ℝ) :
    gamma M 0 1 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_1_2 (M : ℝ) :
    gamma M 0 1 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_1_3 (M : ℝ) :
    gamma M 0 1 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_2_0 (M : ℝ) :
    gamma M 0 2 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_2_1 (M : ℝ) :
    gamma M 0 2 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_2_2 (M : ℝ) :
    gamma M 0 2 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_2_3 (M : ℝ) :
    gamma M 0 2 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_3_0 (M : ℝ) :
    gamma M 0 3 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_3_1 (M : ℝ) :
    gamma M 0 3 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_3_2 (M : ℝ) :
    gamma M 0 3 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_0_3_3 (M : ℝ) :
    gamma M 0 3 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_1_0_0 (M : ℝ) :
    gamma M 1 0 0 = fun y : Coords => M * lapse M (y 1) / (y 1) ^ 2 := by
  funext y
  simp [gamma]

lemma gamma_z_1_0_1 (M : ℝ) :
    gamma M 1 0 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_0_2 (M : ℝ) :
    gamma M 1 0 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_0_3 (M : ℝ) :
    gamma M 1 0 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_1_0 (M : ℝ) :
    gamma M 1 1 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_1_1_1 (M : ℝ) :
    gamma M 1 1 1 = fun y : Coords => -(M / ((y 1) ^ 2 * lapse M (y 1))) := by
  funext y
  simp [gamma]

lemma gamma_z_1_1_2 (M : ℝ) :
    gamma M 1 1 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_1_3 (M : ℝ) :
    gamma M 1 1 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_2_0 (M : ℝ) :
    gamma M 1 2 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_2_1 (M : ℝ) :
    gamma M 1 2 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_1_2_2 (M : ℝ) :
    gamma M 1 2 2 = fun y : Coords => -((y 1) * lapse M (y 1)) := by
  funext y
  simp [gamma]

lemma gamma_z_1_2_3 (M : ℝ) :
    gamma M 1 2 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_3_0 (M : ℝ) :
    gamma M 1 3 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_3_1 (M : ℝ) :
    gamma M 1 3 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_1_3_2 (M : ℝ) :
    gamma M 1 3 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_1_3_3 (M : ℝ) :
    gamma M 1 3 3 = fun y : Coords => -(y 1 * lapse M (y 1) * Real.sin (y 2) ^ 2) := by
  funext y
  simp [gamma]

lemma gamma_z_2_0_0 (M : ℝ) :
    gamma M 2 0 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_0_1 (M : ℝ) :
    gamma M 2 0 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_0_2 (M : ℝ) :
    gamma M 2 0 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_0_3 (M : ℝ) :
    gamma M 2 0 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_1_0 (M : ℝ) :
    gamma M 2 1 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_1_1 (M : ℝ) :
    gamma M 2 1 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_2_1_2 (M : ℝ) :
    gamma M 2 1 2 = fun y : Coords => 1 / (y 1) := by
  funext y
  simp [gamma]

lemma gamma_z_2_1_3 (M : ℝ) :
    gamma M 2 1 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_2_0 (M : ℝ) :
    gamma M 2 2 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_2_2_1 (M : ℝ) :
    gamma M 2 2 1 = fun y : Coords => 1 / (y 1) := by
  funext y
  simp [gamma]

lemma gamma_z_2_2_2 (M : ℝ) :
    gamma M 2 2 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_2_3 (M : ℝ) :
    gamma M 2 2 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_3_0 (M : ℝ) :
    gamma M 2 3 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_3_1 (M : ℝ) :
    gamma M 2 3 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_2_3_2 (M : ℝ) :
    gamma M 2 3 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_2_3_3 (M : ℝ) :
    gamma M 2 3 3 = fun y : Coords => -(Real.sin (y 2) * Real.cos (y 2)) := by
  funext y
  simp [gamma]

lemma gamma_z_3_0_0 (M : ℝ) :
    gamma M 3 0 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_0_1 (M : ℝ) :
    gamma M 3 0 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_0_2 (M : ℝ) :
    gamma M 3 0 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_0_3 (M : ℝ) :
    gamma M 3 0 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_1_0 (M : ℝ) :
    gamma M 3 1 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_1_1 (M : ℝ) :
    gamma M 3 1 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_1_2 (M : ℝ) :
    gamma M 3 1 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_3_1_3 (M : ℝ) :
    gamma M 3 1 3 = fun y : Coords => 1 / (y 1) := by
  funext y
  simp [gamma]

lemma gamma_z_3_2_0 (M : ℝ) :
    gamma M 3 2 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_2_1 (M : ℝ) :
    gamma M 3 2 1 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_z_3_2_2 (M : ℝ) :
    gamma M 3 2 2 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_3_2_3 (M : ℝ) :
    gamma M 3 2 3 = fun y : Coords => Real.cos (y 2) / Real.sin (y 2) := by
  funext y
  simp [gamma]

lemma gamma_z_3_3_0 (M : ℝ) :
    gamma M 3 3 0 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

lemma gamma_nz_3_3_1 (M : ℝ) :
    gamma M 3 3 1 = fun y : Coords => 1 / (y 1) := by
  funext y
  simp [gamma]

lemma gamma_nz_3_3_2 (M : ℝ) :
    gamma M 3 3 2 = fun y : Coords => Real.cos (y 2) / Real.sin (y 2) := by
  funext y
  simp [gamma]

lemma gamma_z_3_3_3 (M : ℝ) :
    gamma M 3 3 3 = fun _ => (0 : ℝ) := by
  funext y
  simp [gamma]

set_option maxHeartbeats 4000000 in
/-- The Riemann tensor of the chart vanishes unless the two lower index pairs are the
pair of the first two indices. -/
lemma riemann_eq_zero_of (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) {a b c d : Fin 4}
    (h : ¬ ((c = a ∧ d = b) ∨ (c = b ∧ d = a))) :
    riemann (schwarzschild M) a b c d x = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [riemann, pd_christoffel_eq M x hr hf hs, christoffel_eq_gamma M x hr hf hs,
      gamma, pd_const, pd_gamma_A M x hr hf, pd_gamma_negA M x hr hf, pd_gamma_B M x hr,
      pd_gamma_rf M x hr,
      pd_gamma_E M x hr, pd_gamma_F M x hr, pd_gamma_Finv M x hr, pd_gamma_G M x,
      pd_gamma_H M x hs,
      gamma_nz_0_0_1 M,
      gamma_nz_0_1_0 M,
      gamma_nz_1_0_0 M,
      gamma_nz_1_1_1 M,
      gamma_nz_1_2_2 M,
      gamma_nz_1_3_3 M,
      gamma_nz_2_1_2 M,
      gamma_nz_2_2_1 M,
      gamma_nz_2_3_3 M,
      gamma_nz_3_1_3 M,
      gamma_nz_3_2_3 M,
      gamma_nz_3_3_1 M,
      gamma_nz_3_3_2 M,
      gamma_z_0_0_0 M,
      gamma_z_0_0_2 M,
      gamma_z_0_0_3 M,
      gamma_z_0_1_1 M,
      gamma_z_0_1_2 M,
      gamma_z_0_1_3 M,
      gamma_z_0_2_0 M,
      gamma_z_0_2_1 M,
      gamma_z_0_2_2 M,
      gamma_z_0_2_3 M,
      gamma_z_0_3_0 M,
      gamma_z_0_3_1 M,
      gamma_z_0_3_2 M,
      gamma_z_0_3_3 M,
      gamma_z_1_0_1 M,
      gamma_z_1_0_2 M,
      gamma_z_1_0_3 M,
      gamma_z_1_1_0 M,
      gamma_z_1_1_2 M,
      gamma_z_1_1_3 M,
      gamma_z_1_2_0 M,
      gamma_z_1_2_1 M,
      gamma_z_1_2_3 M,
      gamma_z_1_3_0 M,
      gamma_z_1_3_1 M,
      gamma_z_1_3_2 M,
      gamma_z_2_0_0 M,
      gamma_z_2_0_1 M,
      gamma_z_2_0_2 M,
      gamma_z_2_0_3 M,
      gamma_z_2_1_0 M,
      gamma_z_2_1_1 M,
      gamma_z_2_1_3 M,
      gamma_z_2_2_0 M,
      gamma_z_2_2_2 M,
      gamma_z_2_2_3 M,
      gamma_z_2_3_0 M,
      gamma_z_2_3_1 M,
      gamma_z_2_3_2 M,
      gamma_z_3_0_0 M,
      gamma_z_3_0_1 M,
      gamma_z_3_0_2 M,
      gamma_z_3_0_3 M,
      gamma_z_3_1_0 M,
      gamma_z_3_1_1 M,
      gamma_z_3_1_2 M,
      gamma_z_3_2_0 M,
      gamma_z_3_2_1 M,
      gamma_z_3_2_2 M,
      gamma_z_3_3_0 M,
      gamma_z_3_3_3 M,
      Fin.sum_univ_four] <;>
    try field_simp <;>
    try ring


/-! ## The mirrored independent components -/

/-- The `R^r{}_{trt}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_1_0_1_0 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 1 0 1 0 x = -2 * M * lapse M (x 1) / (x 1) ^ 3 := by
  have hz : pd 0 (gamma M 1 1 0) x = 0 := by
    rw [show gamma M 1 1 0 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 1 0 1 0, pd_christoffel_eq M x hr hf hs 1 0 0 1,
    gamma_100 M, hz]
  have hpd : pd 1 (fun y : Coords => M * lapse M (y 1) / (y 1) ^ 2) x
      = 2 * M * (3 * M - x 1) / (x 1) ^ 4 := pd_gamma_B M x hr 1
  rw [hpd, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  ring

/-- The `R^θ{}_{tθt}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_2_0_2_0 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 2 0 2 0 x = M * lapse M (x 1) / (x 1) ^ 3 := by
  have hz1 : pd 2 (gamma M 2 0 0) x = 0 := by
    rw [show gamma M 2 0 0 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hz2 : pd 0 (gamma M 2 2 0) x = 0 := by
    rw [show gamma M 2 2 0 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 2 0 2 0, pd_christoffel_eq M x hr hf hs 2 0 0 2,
    hz1, hz2, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp

/-- The `R^φ{}_{tφt}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_3_0_3_0 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 3 0 3 0 x = M * lapse M (x 1) / (x 1) ^ 3 := by
  have hz1 : pd 3 (gamma M 3 0 0) x = 0 := by
    rw [show gamma M 3 0 0 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hz2 : pd 0 (gamma M 3 3 0) x = 0 := by
    rw [show gamma M 3 3 0 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 3 0 3 0, pd_christoffel_eq M x hr hf hs 3 0 0 3,
    hz1, hz2, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp

/-- The `R^θ{}_{rθr}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_2_1_2_1 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 2 1 2 1 x = -(M / ((x 1) ^ 3 * lapse M (x 1))) := by
  have hz : pd 2 (gamma M 2 1 1) x = 0 := by
    rw [show gamma M 2 1 1 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hg : gamma M 2 2 1 = fun y : Coords => 1 / (y 1) := by
    funext y
    simp [gamma]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 2 1 2 1, pd_christoffel_eq M x hr hf hs 2 1 1 2,
    hz, hg]
  have hpd : pd 1 (fun y : Coords => 1 / (y 1)) x = -(1 / (x 1) ^ 2) := pd_gamma_F M x hr 1
  rw [hpd, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  ring

/-- The `R^φ{}_{rφr}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_3_1_3_1 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 3 1 3 1 x = -(M / ((x 1) ^ 3 * lapse M (x 1))) := by
  have hz : pd 3 (gamma M 3 1 1) x = 0 := by
    rw [show gamma M 3 1 1 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hg : gamma M 3 3 1 = fun y : Coords => 1 / (y 1) := by
    funext y
    simp [gamma]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 3 1 3 1, pd_christoffel_eq M x hr hf hs 3 1 1 3,
    hz, hg]
  have hpd : pd 1 (fun y : Coords => 1 / (y 1)) x = -(1 / (x 1) ^ 2) := pd_gamma_F M x hr 1
  rw [hpd, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  ring

/-- The `R^φ{}_{θφθ}` component of the Schwarzschild Riemann tensor. -/
lemma riemann_3_2_3_2 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemann (schwarzschild M) 3 2 3 2 x = 2 * M / (x 1) := by
  have hz : pd 3 (gamma M 3 2 2) x = 0 := by
    rw [show gamma M 3 2 2 = fun _ => (0 : ℝ) from by funext y; simp [gamma], pd_const]
  have hg : gamma M 3 3 2 = fun y : Coords => Real.cos (y 2) / Real.sin (y 2) := by
    funext y
    simp [gamma]
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  rw [riemann, pd_christoffel_eq M x hr hf hs 3 2 3 2, pd_christoffel_eq M x hr hf hs 3 2 2 3,
    hz, hg]
  have hpd : pd 2 (fun y : Coords => Real.cos (y 2) / Real.sin (y 2)) x
      = -(1 / Real.sin (x 2) ^ 2) := pd_gamma_H M x hs 2
  rw [hpd, Fin.sum_univ_four, Fin.sum_univ_four]
  simp (config := { decide := true }) [christoffel_eq_gamma M x hr hf hs, gamma]
  simp only [lapse]
  field_simp
  have hsc := Real.sin_sq_add_cos_sq (x 2)
  linear_combination -(x 1) * hsc

/-- `R_{rtrt}` of the chart. -/
lemma riemannLower_1010 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 1 0 1 0 x = -2 * M / (x 1) ^ 3 := by
  rw [riemannLower_schwarzschild, riemann_1_0_1_0 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{θtθt}` of the chart, first pair reversed. -/
lemma riemannLower_2020 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 2 0 2 0 x = M * lapse M (x 1) / (x 1) := by
  rw [riemannLower_schwarzschild, riemann_2_0_2_0 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{φtφt}` of the chart, first pair reversed. -/
lemma riemannLower_3030 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 3 0 3 0 x
      = M * lapse M (x 1) * Real.sin (x 2) ^ 2 / (x 1) := by
  rw [riemannLower_schwarzschild, riemann_3_0_3_0 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{θrθr}` of the chart, first pair reversed. -/
lemma riemannLower_2121 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 2 1 2 1 x = -M / (x 1 * lapse M (x 1)) := by
  rw [riemannLower_schwarzschild, riemann_2_1_2_1 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{φrφr}` of the chart, first pair reversed. -/
lemma riemannLower_3131 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 3 1 3 1 x
      = -(M * Real.sin (x 2) ^ 2 / (x 1 * lapse M (x 1))) := by
  rw [riemannLower_schwarzschild, riemann_3_1_3_1 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- `R_{φθφθ}` of the chart, first pair reversed. -/
lemma riemannLower_3232 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 3 2 3 2 x = 2 * M * (x 1) * Real.sin (x 2) ^ 2 := by
  rw [riemannLower_schwarzschild, riemann_3_2_3_2 M x hr hf hs]
  simp [schMetricVec]
  field_simp

/-- Antisymmetry of the lowered Riemann tensor of the chart in its last two indices. -/
lemma riemannLower_antisymm (M : ℝ) (x : Coords) (a b c d : Fin 4) :
    riemannLower (schwarzschild M) a b d c x = -riemannLower (schwarzschild M) a b c d x := by
  rw [riemannLower, riemannLower, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by
    rw [riemann_antisymm (g := schwarzschild M) (a := e) (b := b) (c := c) (d := d) (x := x)]
    ring

/-- The lowered Riemann component with all four indices equal vanishes. -/
lemma riemannLower_diag (M : ℝ) (x : Coords) (a : Fin 4) :
    riemannLower (schwarzschild M) a a a a x = 0 := by
  have h : riemann (schwarzschild M) a a a a x = 0 := by
    have hh := riemann_antisymm (g := schwarzschild M) (a := a) (b := a) (c := a) (d := a)
      (x := x)
    linarith
  rw [riemannLower_schwarzschild, h, mul_zero]

/-- The lowered Riemann tensor of the chart vanishes off the pair of its first two
indices. -/
lemma riemannLower_eq_zero_of (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) {a b c d : Fin 4}
    (h : ¬ ((c = a ∧ d = b) ∨ (c = b ∧ d = a))) :
    riemannLower (schwarzschild M) a b c d x = 0 := by
  rw [riemannLower_schwarzschild, riemann_eq_zero_of M x hr hf hs h, mul_zero]

/-- `R_0110` of the chart, last pair reversed. -/
lemma riemannLower_0110 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 0 1 1 0 x = 2 * M / (x 1) ^ 3 := by
  rw [riemannLower_antisymm M x 0 1 0 1, riemannLower_0101 M x hr hf hs]
  ring

/-- `R_0220` of the chart, last pair reversed. -/
lemma riemannLower_0220 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 0 2 2 0 x = -(M * lapse M (x 1) / (x 1)) := by
  rw [riemannLower_antisymm M x 0 2 0 2, riemannLower_0202 M x hr hf hs]
  


/-- `R_0330` of the chart, last pair reversed. -/
lemma riemannLower_0330 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 0 3 3 0 x = -(M * lapse M (x 1) * Real.sin (x 2) ^ 2 / (x 1)) := by
  rw [riemannLower_antisymm M x 0 3 0 3, riemannLower_0303 M x hr hf hs]
  


/-- `R_1221` of the chart, last pair reversed. -/
lemma riemannLower_1221 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 1 2 2 1 x = M / (x 1 * lapse M (x 1)) := by
  rw [riemannLower_antisymm M x 1 2 1 2, riemannLower_1212 M x hr hf hs]
  ring

/-- `R_1331` of the chart, last pair reversed. -/
lemma riemannLower_1331 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 1 3 3 1 x = M * Real.sin (x 2) ^ 2 / (x 1 * lapse M (x 1)) := by
  rw [riemannLower_antisymm M x 1 3 1 3, riemannLower_1313 M x hr hf hs]
  ring

/-- `R_2332` of the chart, last pair reversed. -/
lemma riemannLower_2332 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 2 3 3 2 x = -(2 * M * (x 1) * Real.sin (x 2) ^ 2) := by
  rw [riemannLower_antisymm M x 2 3 2 3, riemannLower_2323 M x hr hf hs]
  


/-- `R_1001` of the chart, last pair reversed. -/
lemma riemannLower_1001 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 1 0 0 1 x = 2 * M / (x 1) ^ 3 := by
  rw [riemannLower_antisymm M x 1 0 1 0, riemannLower_1010 M x hr hf hs]
  ring

/-- `R_2002` of the chart, last pair reversed. -/
lemma riemannLower_2002 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 2 0 0 2 x = -(M * lapse M (x 1) / (x 1)) := by
  rw [riemannLower_antisymm M x 2 0 2 0, riemannLower_2020 M x hr hf hs]
  


/-- `R_3003` of the chart, last pair reversed. -/
lemma riemannLower_3003 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 3 0 0 3 x = -(M * lapse M (x 1) * Real.sin (x 2) ^ 2 / (x 1)) := by
  rw [riemannLower_antisymm M x 3 0 3 0, riemannLower_3030 M x hr hf hs]
  


/-- `R_2112` of the chart, last pair reversed. -/
lemma riemannLower_2112 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 2 1 1 2 x = M / (x 1 * lapse M (x 1)) := by
  rw [riemannLower_antisymm M x 2 1 2 1, riemannLower_2121 M x hr hf hs]
  ring

/-- `R_3113` of the chart, last pair reversed. -/
lemma riemannLower_3113 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 3 1 1 3 x = M * Real.sin (x 2) ^ 2 / (x 1 * lapse M (x 1)) := by
  rw [riemannLower_antisymm M x 3 1 3 1, riemannLower_3131 M x hr hf hs]
  ring

/-- `R_3223` of the chart, last pair reversed. -/
lemma riemannLower_3223 (M : ℝ) (x : Coords) (hr : x 1 ≠ 0)
    (hf : lapse M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    riemannLower (schwarzschild M) 3 2 2 3 x = -(2 * M * (x 1) * Real.sin (x 2) ^ 2) := by
  rw [riemannLower_antisymm M x 3 2 3 2, riemannLower_3232 M x hr hf hs]
  



/-- A sum against a diagonal matrix keeps only the diagonal term. -/
lemma sum_mul_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (f G : ι → ℝ) (a : ι)
    (h : ∀ j, j ≠ a → G j = 0) :
    (∑ j, f j * G j) = f a * G a := by
  have key : ∀ j, f j * G j = if j = a then f j * G j else 0 := by
    intro j
    by_cases hj : j = a
    · simp [hj]
    · simp [hj, h j hj]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_ite_eq' Finset.univ a]
  simp

/-- The four inner sums of the Kretschmann contraction collapse against a diagonal
metric. -/
lemma collapse4 {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ι → ι → ι → ℝ)
    (G : ι → ι → ℝ) (hG : ∀ i j, i ≠ j → G i j = 0) (a b c d : ι) :
    (∑ a' : ι, ∑ b' : ι, ∑ c' : ι, ∑ d' : ι,
        F a' b' c' d' * G a a' * G b b' * G c c' * G d d')
      = F a b c d * G a a * G b b * G c c * G d d := by
  have ha : (∑ a' : ι, ∑ b' : ι, ∑ c' : ι, ∑ d' : ι,
        F a' b' c' d' * G a a' * G b b' * G c c' * G d d')
      = (∑ b' : ι, ∑ c' : ι, ∑ d' : ι,
        F a b' c' d' * G a a * G b b' * G c c' * G d d') := by
    refine Finset.sum_eq_single a ?_ ?_
    · intro e _ he
      rw [hG a e (Ne.symm he)]
      simp
    · intro ha'
      exact absurd (Finset.mem_univ a) ha'
  rw [ha]
  have hb : (∑ b' : ι, ∑ c' : ι, ∑ d' : ι,
        F a b' c' d' * G a a * G b b' * G c c' * G d d')
      = (∑ c' : ι, ∑ d' : ι,
        F a b c' d' * G a a * G b b * G c c' * G d d') := by
    refine Finset.sum_eq_single b ?_ ?_
    · intro e _ he
      rw [hG b e (Ne.symm he)]
      simp
    · intro hb'
      exact absurd (Finset.mem_univ b) hb'
  rw [hb]
  have hc : (∑ c' : ι, ∑ d' : ι,
        F a b c' d' * G a a * G b b * G c c' * G d d')
      = (∑ d' : ι, F a b c d' * G a a * G b b * G c c * G d d') := by
    refine Finset.sum_eq_single c ?_ ?_
    · intro e _ he
      rw [hG c e (Ne.symm he)]
      simp
    · intro hc'
      exact absurd (Finset.mem_univ c) hc'
  rw [hc]
  have hd : (∑ d' : ι, F a b c d' * G a a * G b b * G c c * G d d')
      = (G a a * G b b * G c c) * (∑ d' : ι, F a b c d' * G d d') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hd, sum_mul_diag (fun d' => F a b c d') (fun i => G d i) d
    (fun i hi => hG d i (Ne.symm hi))]
  ring

/-- The full eight-fold Kretschmann contraction collapses against a diagonal metric. -/
lemma collapse8 {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → ι → ι → ι → ℝ)
    (G : ι → ι → ℝ) (hG : ∀ i j, i ≠ j → G i j = 0) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ a' : ι, ∑ b' : ι, ∑ c' : ι, ∑ d' : ι,
        L a b c d * L a' b' c' d' * G a a' * G b b' * G c c' * G d d')
      = ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          L a b c d * L a b c d * G a a * G b b * G c c * G d d := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  exact collapse4 (fun a' b' c' d' => L a b c d * L a' b' c' d') G hG a b c d

set_option maxHeartbeats 4000000 in
/-- The collapsed Kretschmann sum of the chart evaluates to `48 M² / r⁶`. -/
lemma kretschmann_sum_eval (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        riemannLower (schwarzschild M) a b c d x * riemannLower (schwarzschild M) a b c d x
          * ginv (schwarzschild M) x a a * ginv (schwarzschild M) x b b
          * ginv (schwarzschild M) x c c * ginv (schwarzschild M) x d d)
      = 48 * M ^ 2 / (x 1) ^ 6 := by
  have hrM : x 1 - 2 * M ≠ 0 := sub_two_mul_ne_zero hr hf
  simp (config := { decide := true }) [Fin.sum_univ_four,
    ginv_schwarzschild_apply M x hr hf hs, schMetricVec,
    riemannLower_diag M x,
    riemannLower_0101 M x hr hf hs,
      riemannLower_0202 M x hr hf hs,
      riemannLower_0303 M x hr hf hs,
      riemannLower_1212 M x hr hf hs,
      riemannLower_1313 M x hr hf hs,
      riemannLower_2323 M x hr hf hs,
      riemannLower_1010 M x hr hf hs,
      riemannLower_2020 M x hr hf hs,
      riemannLower_3030 M x hr hf hs,
      riemannLower_2121 M x hr hf hs,
      riemannLower_3131 M x hr hf hs,
      riemannLower_3232 M x hr hf hs,
      riemannLower_0110 M x hr hf hs,
      riemannLower_0220 M x hr hf hs,
      riemannLower_0330 M x hr hf hs,
      riemannLower_1221 M x hr hf hs,
      riemannLower_1331 M x hr hf hs,
      riemannLower_2332 M x hr hf hs,
      riemannLower_1001 M x hr hf hs,
      riemannLower_2002 M x hr hf hs,
      riemannLower_3003 M x hr hf hs,
      riemannLower_2112 M x hr hf hs,
      riemannLower_3113 M x hr hf hs,
      riemannLower_3223 M x hr hf hs,
    riemannLower_eq_zero_of M x hr hf hs]
  simp only [lapse]
  field_simp
  ring

/-- The Kretschmann scalar `K = R_{abcd} R^{abcd}`. -/
noncomputable def kretschmann (g : MetricField) (x : Coords) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
      riemannLower g a b c d x * riemannLower g a' b' c' d' x *
        ginv g x a a' * ginv g x b b' * ginv g x c c' * ginv g x d d'

/-- The coordinate Kretschmann scalar of the Schwarzschild chart is `48 M² / r⁶`. -/
lemma kretschmann_schwarzschild (M : ℝ) (x : Coords) (hr : x 1 ≠ 0) (hf : lapse M (x 1) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) :
    kretschmann (schwarzschild M) x = 48 * M ^ 2 / (x 1) ^ 6 := by
  have hdiag : ∀ i j : Fin 4, i ≠ j → ginv (schwarzschild M) x i j = 0 := by
    intro i j hij
    rw [ginv_schwarzschild_apply M x hr hf hs]
    simp [hij]
  rw [kretschmann,
    collapse8 (fun a b c d => riemannLower (schwarzschild M) a b c d x)
      (fun i j => ginv (schwarzschild M) x i j) hdiag]
  exact kretschmann_sum_eval M x hr hf hs

end SCC

/-! ## The frame value of the Schwarzschild curvature -/

/-- The frame sum of squares of the electric Weyl tensor is `48 k²`. -/
lemma frameSumOfSquares_electricWeyl (k : ℝ) :
    (GeneralRelativity.RiemannTensor.frameSumOfSquares
      (GeneralRelativity.Schwarzschild.electricWeylRiemann k)) = 48 * k ^ 2 := by
  simp [GeneralRelativity.RiemannTensor.frameSumOfSquares,
    GeneralRelativity.Schwarzschild.electricWeylRiemann,
    GeneralRelativity.Schwarzschild.electricPart, Fin.sum_univ_four, two_mul, add_assoc]
  ring

/-- The coordinate Kretschmann scalar of the Schwarzschild chart on the interior agrees with the
frame sum of squares of the frame curvature at the same radius. -/
theorem StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction
    (M : ℝ) (hM : 0 < M) (x : StrongCosmicCensorship.Coords)
    (hx : x ∈ StrongCosmicCensorship.schwarzschildInterior M) :
    StrongCosmicCensorship.kretschmann (StrongCosmicCensorship.schwarzschild M) x =
      ((⟨M⟩ : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime).frameRiemann
        (x 1)).frameSumOfSquares := by
  simp only [StrongCosmicCensorship.schwarzschildInterior, Set.mem_ofPred_eq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hr : x 1 ≠ 0 := ne_of_gt h1
  have hf : SCC.lapse M (x 1) ≠ 0 := by
    have hnum : x 1 - 2 * M ≠ 0 := by
      intro h
      have hx2 : x 1 = 2 * M := by linarith [sub_eq_zero.mp h]
      linarith
    have hrw : SCC.lapse M (x 1) = (x 1 - 2 * M) / (x 1) := by
      simp only [SCC.lapse]
      field_simp
    rw [hrw]
    exact div_ne_zero hnum hr
  have hs : Real.sin (x 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h3 h4)
  have hframe : ((⟨M⟩ : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime).frameRiemann
      (x 1)).frameSumOfSquares = 48 * (M / (x 1) ^ 3) ^ 2 := by
    rw [show ((⟨M⟩ : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime).frameRiemann (x 1))
        = GeneralRelativity.Schwarzschild.electricWeylRiemann (M / (x 1) ^ 3) from rfl]
    exact frameSumOfSquares_electricWeyl _
  rw [show StrongCosmicCensorship.kretschmann (StrongCosmicCensorship.schwarzschild M) x
      = SCC.kretschmann (SCC.schwarzschild M) x from rfl,
    SCC.kretschmann_schwarzschild M x hr hf hs, hframe]
  have hr3 : (x 1) ^ 3 ≠ 0 := pow_ne_zero 3 hr
  field_simp

/-- The target statement, in the form the verifier checks. -/
theorem solution (M : ℝ) (hM : 0 < M) (x : StrongCosmicCensorship.Coords)
    (hx : x ∈ StrongCosmicCensorship.schwarzschildInterior M) :
    StrongCosmicCensorship.kretschmann (StrongCosmicCensorship.schwarzschild M) x =
      ((⟨M⟩ : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime).frameRiemann
        (x 1)).frameSumOfSquares :=
  StrongCosmicCensorship.schwarzschild_interior_coordinate_frame_contraction M hM x hx
