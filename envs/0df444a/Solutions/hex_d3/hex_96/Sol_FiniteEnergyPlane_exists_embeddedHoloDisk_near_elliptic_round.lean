-- Prove2me | solution 1 for FiniteEnergyPlane.exists_embeddedHoloDisk_near_elliptic_round
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-07T10:38:20.608603+00:00
-- url     : https://prove2.me/submissions/e8ade209-a1f7-4010-8081-a8fb213afd0f

import Definitions.hex_94.hex_c3.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.hex_85.hex_86.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.hex_e7.hex_a0.Thm_FiniteEnergyPlane_energy_le_loopAction_of_aCoord_eq_zero
import Theorems.hex_a5.hex_86.Thm_FiniteEnergyPlane_hasLoopWind_comp_ccwLoop_sub_of_injOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.Determinant

-- ===== BR2 =====

/-!
# Bridge 2: the round level is strictly star-shaped
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace Bridge

noncomputable section

open FiniteEnergyPlane (roundH)

lemma roundH_smul (r : ℝ) (y : FiniteEnergyPlane.V 1) : roundH (r • y) = r ^ 2 * roundH y := by
  simp only [roundH, FiniteEnergyPlane.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma roundH_def (y : FiniteEnergyPlane.V 1) : roundH y = ∑ k, y k * y k := rfl

lemma roundH_nonneg (y : FiniteEnergyPlane.V 1) : 0 ≤ roundH y := by
  rw [roundH_def]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)

lemma roundH_pos {y : FiniteEnergyPlane.V 1} (hy : y ≠ 0) : 0 < roundH y := by
  rcases (roundH_nonneg y).lt_or_eq with h | h
  · exact h
  · exfalso; apply hy
    rw [roundH_def] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (y k))).1 h.symm
    ext k; simpa using h0 k (Finset.mem_univ _)

lemma roundH_contDiff : ContDiff ℝ ∞ roundH := by
  unfold roundH FiniteEnergyPlane.dot
  exact ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ k)

/-- **The round sphere is a strictly star-shaped level.** -/
theorem roundH_starShaped : FiniteEnergyPlane.IsStrictlyStarShapedLevel roundH := by
  refine ⟨roundH_contDiff, fun u hu => ?_, fun x hx => ?_⟩
  · have hN := roundH_pos hu
    have hs := Real.sqrt_pos.2 hN
    refine ⟨(Real.sqrt (roundH u))⁻¹, ⟨by positivity, ?_⟩, ?_⟩
    · rw [roundH_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    · rintro r ⟨hr, h⟩
      rw [roundH_smul] at h
      have ha : (r * Real.sqrt (roundH u)) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hN.le]; exact h
      have hpos : 0 < r * Real.sqrt (roundH u) := mul_pos hr hs
      have h1 : r * Real.sqrt (roundH u) = 1 := by nlinarith
      exact eq_inv_of_mul_eq_one_left h1
  · have hd : DifferentiableAt ℝ roundH x := (roundH_contDiff.differentiable (by simp)) x
    have hl : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (fderiv ℝ roundH x x) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : (fun t : ℝ => roundH (x + t • x)) = fun t => (1 + t) ^ 2 * roundH x := by
      funext t; rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], roundH_smul]
    have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (2 * roundH x) 0 := by
      rw [e]
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (roundH x)
      exact this.congr_deriv (by simp)
    rw [h1.unique h2, show roundH x = 1 from hx]; norm_num

end

end Bridge

-- ===== HD1 =====

/-!
# Holomorphic disks in the round sphere, part 1: the standard complex structure

For the round level `roundH y = |y|²` and the constant structure `roundJ = j0`:
* the radial projection is `y / |y|` and the Reeb field is `2 j0 x`;
* the symplectization structure `J̃` equals `j0` on `ℂ² ∖ 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma j0_apply_one (v : V 1) : j0 v = ![-v 1, v 0, -v 3, v 2] := by
  ext k; fin_cases k <;> rfl

lemma j0_j0 (v : V 1) : j0 (j0 v) = -v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

lemma j0_add (u v : V 1) : j0 (u + v) = j0 u + j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

lemma j0_smul (c : ℝ) (v : V 1) : j0 (c • v) = c • j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

lemma j0_neg (v : V 1) : j0 (-v) = -j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

lemma j0_sub (u v : V 1) : j0 (u - v) = j0 u - j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

lemma dot_four (u v : V 1) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  show (∑ x : Fin 4, _) = _
  simp [Fin.sum_univ_four]

lemma roundJ_apply (y v : V 1) : roundJ y v = j0 v := by
  ext k; fin_cases k <;> simp [roundJ, j0_apply_one]

lemma roundH_eq (y : V 1) : roundH y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [roundH, dot_four]; ring

/-! ### The radial projection -/

lemma scaleToS_round {y : V 1} (hy : y ≠ 0) :
    0 < scaleToS roundH y ∧ roundH (scaleToS roundH y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ roundH (r • y) = 1 := (Bridge.roundH_starShaped.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma proj_round_mem {y : V 1} (hy : y ≠ 0) : roundH (proj roundH y) = 1 :=
  (scaleToS_round hy).2

lemma dot_j0_j0 (u v : V 1) : dot (j0 u) (j0 v) = dot u v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

lemma roundH_line (x v : V 1) (t : ℝ) :
    roundH (x + t • v) = roundH x + 2 * t * dot x v + t ^ 2 * roundH v := by
  rw [roundH_eq, roundH_eq, roundH_eq, dot_four]; simp; ring

lemma fderiv_roundH (x v : V 1) : fderiv ℝ roundH x v = 2 * dot x v := by
  have hd : DifferentiableAt ℝ roundH x := (Bridge.roundH_contDiff.differentiable (by simp)) x
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (fderiv ℝ roundH x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (2 * dot x v) 0 := by
    have e : (fun t : ℝ => roundH (x + t • v)) =
        fun t => roundH x + 2 * t * dot x v + t ^ 2 * roundH v := funext (roundH_line x v)
    rw [e]
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dot x v)).const_add (roundH x)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (roundH v))
    exact this.congr_deriv (by simp)
  exact h1.unique h2

/-- The gradient of the round Hamiltonian. -/
lemma grad_round (x : V 1) : grad roundH x = (2 : ℝ) • x := by
  ext k
  rw [grad, fderiv_roundH, dot_four]
  fin_cases k <;> simp

lemma liouville_smul_right (x v : V 1) (c : ℝ) : liouville x (c • v) = c * liouville x v := by
  rw [liouville, liouville, omega0, omega0, dot_four, dot_four]; simp; ring

lemma liouville_j0 (x : V 1) : liouville x (j0 x) = roundH x / 2 := by
  rw [liouville, omega0, roundH, dot_j0_j0]

lemma reeb_round {x : V 1} (hx : roundH x = 1) : reeb roundH x = (2 : ℝ) • j0 x := by
  have hl : liouville x (hamVF roundH x) = 1 := by
    rw [hamVF, grad_round, j0_smul, liouville_smul_right, liouville_j0, hx]; norm_num
  rw [reeb, hl, hamVF, grad_round, j0_smul, inv_one, one_smul]

/-- **The symplectization structure of the round sphere is `j0`.** -/
theorem jtilde_round {y : V 1} (hy : y ≠ 0) : Jtilde roundH roundJ y = roundJ y := by
  obtain ⟨hr, hx⟩ := scaleToS_round hy
  have hp : proj roundH y = scaleToS roundH y • y := rfl
  ext1 v
  simp only [Jtilde, hp, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, roundJ_apply]
  generalize scaleToS roundH y = r at hr hx ⊢
  rw [reeb_round hx]
  simp only [j0_sub, j0_smul, j0_j0]
  have hr0 : r ≠ 0 := hr.ne'
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, j0_smul]
  field_simp
  ring

end

end FiniteEnergyPlane

-- ===== HD2 =====

/-!
# Holomorphic disks in the round sphere, part 2: compatibility and unitary frames

* `roundJ` is a compatible complex structure on the contact planes of the round sphere.
* For `c ∈ S³`, the unitary map `Uc c (w₁, w₂) = w₁ v + w₂ c` (with `v = (-w̄₂(c), w̄₁(c))`) sends
  `p₀ = (0,0,1,0)` to `c`, commutes with `j0`, preserves the norm and the Liouville form.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma dot_comm' (u v : V 1) : dot u v = dot v u := by rw [dot_four, dot_four]; ring

lemma dot_j0_right (u v : V 1) : dot u (j0 v) = -dot (j0 u) v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

lemma omega0_apply (u v : V 1) : omega0 u v = dot (j0 u) v := rfl

lemma isInXi_round {x v : V 1} :
    IsInXi roundH x v ↔ dot (j0 x) v = 0 ∧ dot x v = 0 := by
  unfold IsInXi liouville
  rw [fderiv_roundH, omega0_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

lemma roundJ_contDiff : ContDiff ℝ ∞ roundJ := contDiff_const

lemma dot_self_pos {v : V 1} (hv : v ≠ 0) : 0 < dot v v := by
  have := Bridge.roundH_pos hv; exact this

/-- **`roundJ` is a compatible complex structure on `ξ`.** -/
theorem roundJ_compatible : IsCompatibleXiStructure roundH roundJ := by
  refine ⟨roundJ_contDiff, fun x _ v w hv hw => ?_⟩
  rw [isInXi_round] at hv hw
  simp only [roundJ_apply]
  refine ⟨?_, j0_j0 v, fun hv0 => ?_, ?_⟩
  · rw [isInXi_round, dot_j0_j0, dot_j0_right]; exact ⟨hv.2, by rw [hv.1]; ring⟩
  · rw [omega0_apply, dot_j0_j0]; exact dot_self_pos hv0
  · rw [omega0_apply, omega0_apply, dot_four, dot_four]; simp [j0_apply_one]; ring

/-! ### Unitary frames -/

/-- The unitary map `(w₁, w₂) ↦ w₁ v + w₂ c` with `v = (-w̄₂(c), w̄₁(c))`. -/
def Uc (c : V 1) (y : V 1) : V 1 := ![
    -y 0 * c 2 - y 1 * c 3 + y 2 * c 0 - y 3 * c 1,
    y 0 * c 3 - y 1 * c 2 + y 2 * c 1 + y 3 * c 0,
    y 0 * c 0 + y 1 * c 1 + y 2 * c 2 - y 3 * c 3,
    -y 0 * c 1 + y 1 * c 0 + y 2 * c 3 + y 3 * c 2]

lemma Uc_apply (c y : V 1) : Uc c y = ![
    -y 0 * c 2 - y 1 * c 3 + y 2 * c 0 - y 3 * c 1,
    y 0 * c 3 - y 1 * c 2 + y 2 * c 1 + y 3 * c 0,
    y 0 * c 0 + y 1 * c 1 + y 2 * c 2 - y 3 * c 3,
    -y 0 * c 1 + y 1 * c 0 + y 2 * c 3 + y 3 * c 2] := rfl

/-- `Uc c` as a continuous linear map. -/
def UcL (c : V 1) : V 1 →L[ℝ] V 1 := LinearMap.toContinuousLinearMap
    { toFun := Uc c
      map_add' := fun a b => by ext k; fin_cases k <;> simp [Uc] <;> ring
      map_smul' := fun r a => by ext k; fin_cases k <;> simp [Uc] <;> ring }

lemma UcL_apply (c y : V 1) : UcL c y = Uc c y := rfl

lemma Uc_p0 (c : V 1) : Uc c ![0, 0, 1, 0] = c := by
  ext k; fin_cases k <;> simp [Uc_apply]

lemma Uc_j0 (c y : V 1) : Uc c (j0 y) = j0 (Uc c y) := by
  ext k; fin_cases k <;> simp [Uc_apply, j0_apply_one] <;> ring

lemma roundH_Uc {c : V 1} (hc : roundH c = 1) (y : V 1) : roundH (Uc c y) = roundH y := by
  rw [roundH_eq] at hc
  rw [roundH_eq, roundH_eq, Uc_apply]; simp
  linear_combination (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) * hc

lemma dot_Uc {c : V 1} (hc : roundH c = 1) (y z : V 1) : dot (Uc c y) (Uc c z) = dot y z := by
  rw [roundH_eq] at hc
  rw [dot_four, dot_four, Uc_apply, Uc_apply]; simp
  linear_combination (y 0 * z 0 + y 1 * z 1 + y 2 * z 2 + y 3 * z 3) * hc

lemma liouville_Uc {c : V 1} (hc : roundH c = 1) (y z : V 1) :
    liouville (Uc c y) (Uc c z) = liouville y z := by
  rw [liouville, liouville, omega0_apply, omega0_apply, ← Uc_j0, dot_Uc hc]

lemma omega0_Uc {c : V 1} (hc : roundH c = 1) (y z : V 1) :
    omega0 (Uc c y) (Uc c z) = omega0 y z := by
  rw [omega0_apply, omega0_apply, ← Uc_j0, dot_Uc hc]

end

end FiniteEnergyPlane

-- ===== HD3 =====

/-!
# Holomorphic disks in the round sphere, part 3: graph coordinates

In the unitary frame `Uc c`, a point `y` of the round sphere is `(a, w)` with `a, w ∈ ℂ`,
`|a|² + |w|² = 1`. Near `p₀ = (0, 0, 1, 0)`, `w = √(1 - |a|²) e^{iθ}` with `θ = arg w`.
`gm a θ` is this point; the flat model is `θ = 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

/-- The inverse unitary frame. -/
def Ucinv (c : V 1) (y : V 1) : V 1 := ![
    -c 2 * y 0 + c 3 * y 1 + c 0 * y 2 - c 1 * y 3,
    -c 3 * y 0 - c 2 * y 1 + c 1 * y 2 + c 0 * y 3,
    c 0 * y 0 + c 1 * y 1 + c 2 * y 2 + c 3 * y 3,
    -c 1 * y 0 + c 0 * y 1 - c 3 * y 2 + c 2 * y 3]

lemma Uc_Ucinv {c : V 1} (hc : roundH c = 1) (y : V 1) : Uc c (Ucinv c y) = y := by
  rw [roundH_eq] at hc
  ext k; fin_cases k
  · simp [Uc, Ucinv]; linear_combination (y 0) * hc
  · simp [Uc, Ucinv]; linear_combination (y 1) * hc
  · simp [Uc, Ucinv]; linear_combination (y 2) * hc
  · simp [Uc, Ucinv]; linear_combination (y 3) * hc

lemma Ucinv_Uc {c : V 1} (hc : roundH c = 1) (y : V 1) : Ucinv c (Uc c y) = y := by
  rw [roundH_eq] at hc
  ext k; fin_cases k
  · simp [Uc, Ucinv]; linear_combination (y 0) * hc
  · simp [Uc, Ucinv]; linear_combination (y 1) * hc
  · simp [Uc, Ucinv]; linear_combination (y 2) * hc
  · simp [Uc, Ucinv]; linear_combination (y 3) * hc

lemma Ucinv_contDiff (c : V 1) : ContDiff ℝ ∞ (Ucinv c) := by
  unfold Ucinv; refine contDiff_pi.2 fun k => ?_; fin_cases k <;> simp <;> fun_prop

lemma Uc_contDiff (c : V 1) : ContDiff ℝ ∞ (Uc c) := by
  unfold Uc; refine contDiff_pi.2 fun k => ?_; fin_cases k <;> simp <;> fun_prop

/-- The graph model point `(a, √(1-|a|²) e^{iθ})`. -/
def gm (a : ℂ) (θ : ℝ) : V 1 :=
  ![a.re, a.im, Real.sqrt (1 - ‖a‖ ^ 2) * Real.cos θ, Real.sqrt (1 - ‖a‖ ^ 2) * Real.sin θ]

lemma roundH_gm {a : ℂ} (ha : ‖a‖ ≤ 1) (θ : ℝ) : roundH (gm a θ) = 1 := by
  rw [roundH_eq]
  simp only [gm]; simp
  have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [mul_pow, mul_pow, Real.sq_sqrt h1]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The first complex coordinate in the frame. -/
def coordA (c y : V 1) : ℂ := ⟨Ucinv c y 0, Ucinv c y 1⟩

/-- The second complex coordinate in the frame. -/
def coordW (c y : V 1) : ℂ := ⟨Ucinv c y 2, Ucinv c y 3⟩

lemma norm_coord {c : V 1} (hc : roundH c = 1) {y : V 1} (hy : roundH y = 1) :
    ‖coordA c y‖ ^ 2 + ‖coordW c y‖ ^ 2 = 1 := by
  have h := roundH_Uc hc (Ucinv c y)
  rw [Uc_Ucinv hc, hy, roundH_eq] at h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [coordA, coordW]; linarith

/-- **Graph representation**: a sphere point with `Re w > 0` is `gm a (arg w)` in the frame. -/
theorem eq_Uc_gm {c : V 1} (hc : roundH c = 1) {y : V 1} (hy : roundH y = 1)
    (hw : 0 < (coordW c y).re) :
    y = Uc c (gm (coordA c y) (Complex.arg (coordW c y))) := by
  have hn := norm_coord hc hy
  have hW : ‖coordW c y‖ = Real.sqrt (1 - ‖coordA c y‖ ^ 2) := by
    rw [← hn]; simp [Real.sqrt_sq (norm_nonneg _)]
  have hre : (coordW c y).re = ‖coordW c y‖ * Real.cos (Complex.arg (coordW c y)) :=
    (Complex.norm_mul_cos_arg _).symm
  have him : (coordW c y).im = ‖coordW c y‖ * Real.sin (Complex.arg (coordW c y)) :=
    (Complex.norm_mul_sin_arg _).symm
  have h : gm (coordA c y) (Complex.arg (coordW c y)) = Ucinv c y := by
    ext k; fin_cases k
    · rfl
    · rfl
    · show Real.sqrt _ * _ = _; rw [← hW, ← hre]; rfl
    · show Real.sqrt _ * _ = _; rw [← hW, ← him]; rfl
  rw [h, Uc_Ucinv hc]

end

end FiniteEnergyPlane

-- ===== HD4 =====

/-!
# Holomorphic disks in the round sphere, part 4: the characteristic field of a graph

For `G z = Uc c (gm (A z) (T z))` with `|A| < 1`:
`λ(G)(DG w) = ½ [(Re A · Im(DA w) - Im A · Re(DA w)) + (1 - |A|²) DT w]`, hence an explicit
characteristic field, and `DA (charField G) = ½ [det(DA) A + (1-|A|²) DA(T_t - i T_s)]`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma liouville_Uc_apply {c : V 1} (hc : roundH c = 1) (y v : V 1) :
    liouville (Uc c y) (UcL c v) = liouville y v := by
  rw [UcL_apply, liouville_Uc hc]

/-- The Liouville form on a curve through the graph model. -/
lemma liouville_gm_curve {a : ℝ → ℂ} {θ : ℝ → ℝ} {a' : ℂ} {θ' : ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hθ : HasDerivAt θ θ' t) (h1 : ‖a t‖ < 1) :
    ∃ v : V 1, HasDerivAt (fun s => gm (a s) (θ s)) v t ∧
      liouville (gm (a t) (θ t)) v =
        ((a t).re * a'.im - (a t).im * a'.re + (1 - ‖a t‖ ^ 2) * θ') / 2 := by
  have hpos : 0 < 1 - ‖a t‖ ^ 2 := by nlinarith [norm_nonneg (a t)]
  have hn : HasDerivAt (fun s => ‖a s‖ ^ 2) (2 * ((a t).re * a'.re + (a t).im * a'.im)) t := by
    have hre : HasDerivAt (fun s => (a s).re) a'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ha
    have him : HasDerivAt (fun s => (a s).im) a'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ha
    have e : (fun s => ‖a s‖ ^ 2) = fun s => (a s).re * (a s).re + (a s).im * (a s).im := by
      funext s; rw [Complex.sq_norm, Complex.normSq_apply]
    rw [e]; exact ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)
  set ρ' := (-(2 * ((a t).re * a'.re + (a t).im * a'.im))) / (2 * Real.sqrt (1 - ‖a t‖ ^ 2))
  have hρ : HasDerivAt (fun s => Real.sqrt (1 - ‖a s‖ ^ 2)) ρ' t := by
    have := ((hasDerivAt_const t (1 : ℝ)).sub hn).sqrt hpos.ne'
    exact this.congr_deriv (by simp [ρ'])
  set ρ := Real.sqrt (1 - ‖a t‖ ^ 2)
  refine ⟨![a'.re, a'.im, ρ' * Real.cos (θ t) - ρ * Real.sin (θ t) * θ',
    ρ' * Real.sin (θ t) + ρ * Real.cos (θ t) * θ'], ?_, ?_⟩
  · rw [hasDerivAt_pi]; intro k; fin_cases k
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ha
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ha
    · have := hρ.mul (hθ.cos)
      exact this.congr_deriv (by simp [ρ]; ring)
    · have := hρ.mul (hθ.sin)
      exact this.congr_deriv (by simp [ρ]; ring)
  · have hρsq : Real.sqrt (1 - ‖a t‖ ^ 2) * Real.sqrt (1 - ‖a t‖ ^ 2) = 1 - ‖a t‖ ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [liouville, omega0_apply, dot_four, j0_apply_one]
    simp only [gm, ρ]
    simp
    have hcs := Real.sin_sq_add_cos_sq (θ t)
    linear_combination (θ' * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2)) * hρsq +
      ((1 - ‖a t‖ ^ 2) * θ') * hcs

end

end FiniteEnergyPlane

-- ===== HD5 =====

/-!
# Holomorphic disks in the round sphere, part 5: the characteristic field of `Uc ∘ gm (A, T)`
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

variable {c : V 1} (hc : roundH c = 1) {A : ℂ → ℂ} {T : ℂ → ℝ}

/-- The graph map. -/
def gG (c : V 1) (A : ℂ → ℂ) (T : ℂ → ℝ) (z : ℂ) : V 1 := Uc c (gm (A z) (T z))

include hc in
/-- **The Liouville form on the graph map.** -/
theorem liouville_gG {z : ℂ} (hA : DifferentiableAt ℝ A z) (hT : DifferentiableAt ℝ T z)
    (h1 : ‖A z‖ < 1) (hG : DifferentiableAt ℝ (gG c A T) z) (w : ℂ) :
    liouville (gG c A T z) (fderiv ℝ (gG c A T) z w) =
      ((A z).re * (fderiv ℝ A z w).im - (A z).im * (fderiv ℝ A z w).re +
        (1 - ‖A z‖ ^ 2) * fderiv ℝ T z w) / 2 := by
  have hl : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have ha : HasDerivAt (fun s : ℝ => A (z + s • w)) (fderiv ℝ A z w) 0 :=
    hA.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hθ : HasDerivAt (fun s : ℝ => T (z + s • w)) (fderiv ℝ T z w) 0 :=
    hT.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h1' : ‖A (z + (0 : ℝ) • w)‖ < 1 := by simpa using h1
  obtain ⟨v, hv, hlv⟩ := liouville_gm_curve ha hθ h1'
  have hG1 : HasDerivAt (fun s : ℝ => gG c A T (z + s • w)) (fderiv ℝ (gG c A T) z w) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hG2 : HasDerivAt (fun s : ℝ => gG c A T (z + s • w)) (UcL c v) 0 :=
    (UcL c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  rw [hG1.unique hG2, show gG c A T z = Uc c (gm (A (z + (0 : ℝ) • w)) (T (z + (0 : ℝ) • w))) by
    simp [gG], liouville_Uc_apply hc, hlv]
  simp

include hc in
/-- **The characteristic field of the graph map.** -/
theorem charField_gG {z : ℂ} (hA : DifferentiableAt ℝ A z) (hT : DifferentiableAt ℝ T z)
    (h1 : ‖A z‖ < 1) (hG : DifferentiableAt ℝ (gG c A T) z) :
    charField (gG c A T) z =
      ⟨((A z).re * (fderiv ℝ A z Complex.I).im - (A z).im * (fderiv ℝ A z Complex.I).re +
          (1 - ‖A z‖ ^ 2) * fderiv ℝ T z Complex.I) / 2,
        -(((A z).re * (fderiv ℝ A z 1).im - (A z).im * (fderiv ℝ A z 1).re +
          (1 - ‖A z‖ ^ 2) * fderiv ℝ T z 1) / 2)⟩ := by
  unfold charField ds dt
  rw [liouville_gG hc hA hT h1 hG, liouville_gG hc hA hT h1 hG]

/-- The determinant of a real-linear map of `ℂ`. -/
lemma det_complex (L : ℂ →L[ℝ] ℂ) : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) =
    (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma apply_mk (L : ℂ →L[ℝ] ℂ) (x y : ℝ) : L ⟨x, y⟩ = x • L 1 + y • L Complex.I := by
  have : (⟨x, y⟩ : ℂ) = x • (1 : ℂ) + y • Complex.I := by apply Complex.ext <;> simp
  rw [this, map_add, map_smul, map_smul]

/-- The algebraic identity behind the change of variables: applying `DA` to the characteristic
field of the graph map. -/
lemma DA_charField_identity (L : ℂ →L[ℝ] ℂ) (a : ℂ) (r tI t1 : ℝ) :
    L ⟨(a.re * (L Complex.I).im - a.im * (L Complex.I).re + r * tI) / 2,
        -((a.re * (L 1).im - a.im * (L 1).re + r * t1) / 2)⟩ =
      (1 / 2 : ℝ) • (LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) • a + r • L ⟨tI, -t1⟩) := by
  rw [det_complex, apply_mk L _ _, apply_mk L tI (-t1)]
  apply Complex.ext <;> simp <;> ring

end

end FiniteEnergyPlane

-- ===== HD6 =====

/-!
# Holomorphic disks in the round sphere, part 6: the graph chart of a disk near a point
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

/-- `Im (conj a * b)`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- The characteristic field of `Uc c ∘ gm (A, T)` as an expression in `A, T`. -/
def cfE (A : ℂ → ℂ) (T : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨(cross (A z) (fderiv ℝ A z Complex.I) + (1 - ‖A z‖ ^ 2) * fderiv ℝ T z Complex.I) / 2,
    -((cross (A z) (fderiv ℝ A z 1) + (1 - ‖A z‖ ^ 2) * fderiv ℝ T z 1) / 2)⟩

lemma charField_congr {e e' : ℂ → V 1} {z : ℂ} (h : e =ᶠ[𝓝 z] e') :
    charField e z = charField e' z := by
  unfold charField ds dt
  rw [h.fderiv_eq, h.eq_of_nhds]

lemma charField_gG_cfE {c : V 1} (hc : roundH c = 1) {A : ℂ → ℂ} {T : ℂ → ℝ} {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hT : DifferentiableAt ℝ T z)
    (h1 : ‖A z‖ < 1) (hG : DifferentiableAt ℝ (gG c A T) z) :
    charField (gG c A T) z = cfE A T z := by
  rw [charField_gG hc hA hT h1 hG]; rfl

lemma coordA_contDiff (c : V 1) : ContDiff ℝ ∞ (coordA c) := by
  have h := Ucinv_contDiff c
  have h0 : ContDiff ℝ ∞ (fun y => Ucinv c y 0) := (contDiff_apply ℝ ℝ (0 : Fin 4)).comp h
  have h1 : ContDiff ℝ ∞ (fun y => Ucinv c y 1) := (contDiff_apply ℝ ℝ (1 : Fin 4)).comp h
  have : coordA c = fun y => (Ucinv c y 0 : ℂ) + (Ucinv c y 1 : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [coordA]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

lemma coordW_contDiff (c : V 1) : ContDiff ℝ ∞ (coordW c) := by
  have h := Ucinv_contDiff c
  have h0 : ContDiff ℝ ∞ (fun y => Ucinv c y 2) := (contDiff_apply ℝ ℝ (2 : Fin 4)).comp h
  have h1 : ContDiff ℝ ∞ (fun y => Ucinv c y 3) := (contDiff_apply ℝ ℝ (3 : Fin 4)).comp h
  have : coordW c = fun y => (Ucinv c y 2 : ℂ) + (Ucinv c y 3 : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [coordW]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

lemma Ucinv_self {c : V 1} (hc : roundH c = 1) : Ucinv c c = ![0, 0, 1, 0] := by
  rw [roundH_eq] at hc
  ext k; fin_cases k <;> simp [Ucinv] <;> linarith

lemma coordA_self {c : V 1} (hc : roundH c = 1) : coordA c c = 0 := by
  apply Complex.ext <;> simp [coordA, Ucinv_self hc]

lemma coordW_self {c : V 1} (hc : roundH c = 1) : coordW c c = 1 := by
  apply Complex.ext <;> simp [coordW, Ucinv_self hc]

lemma coordA_Uc_gm {c : V 1} (hc : roundH c = 1) (a : ℂ) (θ : ℝ) :
    coordA c (Uc c (gm a θ)) = a := by
  apply Complex.ext <;> simp [coordA, Ucinv_Uc hc, gm]

lemma contDiffAt_gm_comp {A : ℂ → ℂ} {T : ℂ → ℝ} {z : ℂ} (hA : ContDiffAt ℝ ∞ A z)
    (hT : ContDiffAt ℝ ∞ T z) (h1 : ‖A z‖ < 1) :
    ContDiffAt ℝ ∞ (fun w => gm (A w) (T w)) z := by
  have hn : ContDiffAt ℝ ∞ (fun w => 1 - ‖A w‖ ^ 2) z :=
    contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp z hA)
  have hs : ContDiffAt ℝ ∞ (fun w => Real.sqrt (1 - ‖A w‖ ^ 2)) z := by
    apply hn.sqrt
    have : ‖A z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (A z)]
    linarith
  have hre : ContDiffAt ℝ ∞ (fun w => (A w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z hA
  have him : ContDiffAt ℝ ∞ (fun w => (A w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z hA
  have hc : ContDiffAt ℝ ∞ (fun w => Real.cos (T w)) z := Real.contDiff_cos.contDiffAt.comp z hT
  have hsn : ContDiffAt ℝ ∞ (fun w => Real.sin (T w)) z := Real.contDiff_sin.contDiffAt.comp z hT
  unfold gm
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · simpa using hre
  · simpa using him
  · simpa using hs.mul hc
  · simpa using hs.mul hsn

lemma contDiffAt_gG {c : V 1} {A : ℂ → ℂ} {T : ℂ → ℝ} {z : ℂ} (hA : ContDiffAt ℝ ∞ A z)
    (hT : ContDiffAt ℝ ∞ T z) (h1 : ‖A z‖ < 1) : ContDiffAt ℝ ∞ (gG c A T) z :=
  (Uc_contDiff c).contDiffAt.comp z (contDiffAt_gm_comp hA hT h1)

/-! ### The chart of a disk -/

/-- The `a`-coordinate of `e` in the frame at `c`. -/
def chA (c : V 1) (e : ℂ → V 1) (z : ℂ) : ℂ := coordA c (e z)

/-- The angle coordinate of `e` in the frame at `c`. -/
def chT (c : V 1) (e : ℂ → V 1) (z : ℂ) : ℝ := (Complex.log (coordW c (e z))).im

variable {e : ℂ → V 1} {z₀ : ℂ}

lemma chA_contDiff (c : V 1) (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (chA c e) :=
  (coordA_contDiff c).comp he

lemma chT_contDiffAt (c : V 1) (he : ContDiff ℝ ∞ e) {z : ℂ}
    (hz : coordW c (e z) ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (chT c e) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z => coordW c (e z)) z :=
    ((coordW_contDiff c).comp he).contDiffAt
  have h2 : ContDiffAt ℝ ∞ Complex.log (coordW c (e z)) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  exact Complex.imCLM.contDiff.contDiffAt.comp z (h2.comp z h1)

lemma chA_self (he0 : roundH (e z₀) = 1) : chA (e z₀) e z₀ = 0 := coordA_self he0

lemma chT_self (he0 : roundH (e z₀) = 1) : chT (e z₀) e z₀ = 0 := by
  simp [chT, coordW_self he0]

lemma eventually_re_pos (he : ContDiff ℝ ∞ e) (he0 : roundH (e z₀) = 1) :
    ∀ᶠ z in 𝓝 z₀, 0 < (coordW (e z₀) (e z)).re := by
  have hc : ContinuousAt (fun z => (coordW (e z₀) (e z)).re) z₀ :=
    (Complex.continuous_re.comp ((coordW_contDiff _).continuous.comp he.continuous)).continuousAt
  have : (0 : ℝ) < (coordW (e z₀) (e z₀)).re := by simp [coordW_self he0]
  exact hc.eventually (lt_mem_nhds this)

lemma eventually_chA_lt (he : ContDiff ℝ ∞ e) (he0 : roundH (e z₀) = 1) :
    ∀ᶠ z in 𝓝 z₀, ‖chA (e z₀) e z‖ < 1 := by
  have hc : ContinuousAt (fun z => ‖chA (e z₀) e z‖) z₀ :=
    ((chA_contDiff _ he).continuous.norm).continuousAt
  have : ‖chA (e z₀) e z₀‖ < 1 := by simp [chA_self he0]
  exact hc.eventually (gt_mem_nhds this)

lemma eq_gG_of (he0 : roundH (e z₀) = 1) {z : ℂ} (hS : roundH (e z) = 1)
    (hw : 0 < (coordW (e z₀) (e z)).re) :
    e z = gG (e z₀) (chA (e z₀) e) (chT (e z₀) e) z := by
  unfold gG chA chT
  rw [Complex.log_im]
  exact eq_Uc_gm he0 hS hw

/-- The good neighbourhood: on the sphere, `Re w > 0`. -/
lemma eventually_good (he : ContDiff ℝ ∞ e) (he0 : roundH (e z₀) = 1)
    (hS : ∀ᶠ z in 𝓝 z₀, roundH (e z) = 1) :
    ∀ᶠ z in 𝓝 z₀, roundH (e z) = 1 ∧ 0 < (coordW (e z₀) (e z)).re ∧ ‖chA (e z₀) e z‖ < 1 :=
  hS.and ((eventually_re_pos he he0).and (eventually_chA_lt he he0))

lemma charField_eventually_eq (he : ContDiff ℝ ∞ e) (he0 : roundH (e z₀) = 1)
    (hS : ∀ᶠ z in 𝓝 z₀, roundH (e z) = 1) :
    charField e =ᶠ[𝓝 z₀] cfE (chA (e z₀) e) (chT (e z₀) e) := by
  filter_upwards [(eventually_good he he0 hS).eventually_nhds] with z hz
  have hrep : e =ᶠ[𝓝 z] gG (e z₀) (chA (e z₀) e) (chT (e z₀) e) :=
    hz.mono fun w hw => eq_gG_of he0 hw.1 hw.2.1
  have hz' := hz.self_of_nhds
  rw [charField_congr hrep]
  apply charField_gG_cfE he0 ((chA_contDiff _ he).differentiable (by simp) z)
  · exact (chT_contDiffAt _ he (Complex.mem_slitPlane_iff.2 (Or.inl hz'.2.1))).differentiableAt
      (by simp)
  · exact hz'.2.2
  · exact ((he.differentiable (by simp) z).congr_of_eventuallyEq hrep.symm)

end

end FiniteEnergyPlane

-- ===== HD7 =====

/-!
# Holomorphic disks in the round sphere, part 7: the linearization at a zero of the chart
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma trace_complex (L : ℂ →L[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ (L : ℂ →ₗ[ℝ] ℂ) = (L 1).re + (L Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma cross_antisymm (a b : ℂ) : cross a b = -cross b a := by unfold cross; ring

lemma det_eq_cross (L : ℂ →L[ℝ] ℂ) :
    LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = cross (L 1) (L Complex.I) := by
  rw [det_complex]; unfold cross; ring

variable {z₀ : ℂ}

lemma hasFDerivAt_cross_of_zero {A B : ℂ → ℂ} {A' : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt A A' z₀)
    (hA0 : A z₀ = 0) (hB : DifferentiableAt ℝ B z₀) :
    HasFDerivAt (fun z => cross (A z) (B z))
      ((B z₀).im • (Complex.reCLM ∘L A') - (B z₀).re • (Complex.imCLM ∘L A')) z₀ := by
  have hre : HasFDerivAt (fun z => (A z).re) (Complex.reCLM ∘L A') z₀ :=
    Complex.reCLM.hasFDerivAt.comp z₀ hA
  have him : HasFDerivAt (fun z => (A z).im) (Complex.imCLM ∘L A') z₀ :=
    Complex.imCLM.hasFDerivAt.comp z₀ hA
  have hBre : HasFDerivAt (fun z => (B z).re) (Complex.reCLM ∘L fderiv ℝ B z₀) z₀ :=
    Complex.reCLM.hasFDerivAt.comp z₀ hB.hasFDerivAt
  have hBim : HasFDerivAt (fun z => (B z).im) (Complex.imCLM ∘L fderiv ℝ B z₀) z₀ :=
    Complex.imCLM.hasFDerivAt.comp z₀ hB.hasFDerivAt
  have h := (hre.mul hBim).sub (him.mul hBre)
  simp only [hA0, Complex.zero_re, Complex.zero_im, zero_smul, zero_add] at h
  exact h

lemma hasFDerivAt_one_sub_normSq_of_zero {A : ℂ → ℂ} {A' : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt A A' z₀) (hA0 : A z₀ = 0) :
    HasFDerivAt (fun z => 1 - ‖A z‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) z₀ := by
  have h := (hasFDerivAt_const (1 : ℝ) z₀).sub (hA.norm_sq)
  rw [show (0 : ℂ →L[ℝ] ℝ) = 0 - (2 : ℕ) • (innerSL ℝ (A z₀)).comp A' by simp [hA0]]
  exact h

lemma hasFDerivAt_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℂ → F} (hT : ContDiffAt ℝ 2 T z₀) (v : ℂ) :
    HasFDerivAt (fun z => fderiv ℝ T z v) ((fderiv ℝ (fderiv ℝ T) z₀).flip v) z₀ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ T) z₀ := hT.fderiv_right (m := 1) (by norm_num)
  have h2 := (h1.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v z₀)
  simpa using h2

/-- **The linearization of `cfE` at a zero of `A`.** -/
theorem hasFDerivAt_cfE {A : ℂ → ℂ} {T : ℂ → ℝ} (hA : ContDiffAt ℝ 2 A z₀)
    (hT : ContDiffAt ℝ 2 T z₀) (hA0 : A z₀ = 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (cfE A T) L z₀ ∧
      (∀ v, (L v).re = (cross (fderiv ℝ A z₀ v) (fderiv ℝ A z₀ Complex.I) +
          fderiv ℝ (fderiv ℝ T) z₀ v Complex.I) / 2) ∧
      (∀ v, (L v).im = -((cross (fderiv ℝ A z₀ v) (fderiv ℝ A z₀ 1) +
          fderiv ℝ (fderiv ℝ T) z₀ v 1) / 2)) := by
  have hAd : HasFDerivAt A (fderiv ℝ A z₀) z₀ := (hA.differentiableAt (by norm_num)).hasFDerivAt
  have hAI : DifferentiableAt ℝ (fun z => fderiv ℝ A z Complex.I) z₀ :=
    (hasFDerivAt_fderiv_apply hA Complex.I).differentiableAt
  have hA1 : DifferentiableAt ℝ (fun z => fderiv ℝ A z 1) z₀ :=
    (hasFDerivAt_fderiv_apply hA 1).differentiableAt
  have hr := hasFDerivAt_one_sub_normSq_of_zero hAd hA0
  have hTI := hasFDerivAt_fderiv_apply hT Complex.I
  have hT1 := hasFDerivAt_fderiv_apply hT 1
  have hp1 := ((hasFDerivAt_cross_of_zero hAd hA0 hAI).add (hr.mul hTI)).const_smul (1 / 2 : ℝ)
  have hp2 := (((hasFDerivAt_cross_of_zero hAd hA0 hA1).add (hr.mul hT1)).const_smul
    (1 / 2 : ℝ)).neg
  have hp := (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt).comp z₀
    (hp1.prodMk hp2)
  refine ⟨_, hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_), ?_, ?_⟩
  · apply Complex.ext <;> simp [cfE] <;> ring
  · intro v
    simp [hA0, cross]
    ring
  · intro v
    simp [hA0, cross]
    ring

lemma apply_eq_re_im {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : ℂ →L[ℝ] F) (v : ℂ) : L v = v.re • L 1 + v.im • L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [show (v.re : ℂ) + v.im * Complex.I = v.re • (1 : ℂ) + v.im • Complex.I by
    apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]

/-- The trace of the linearization: `det DA(z₀)`, by the symmetry of `D²T`. -/
lemma trace_of_hasFDerivAt_cfE {A : ℂ → ℂ} {T : ℂ → ℝ} (hT : ContDiffAt ℝ 2 T z₀)
    {L : ℂ →L[ℝ] ℂ}
    (hre : ∀ v, (L v).re = (cross (fderiv ℝ A z₀ v) (fderiv ℝ A z₀ Complex.I) +
          fderiv ℝ (fderiv ℝ T) z₀ v Complex.I) / 2)
    (him : ∀ v, (L v).im = -((cross (fderiv ℝ A z₀ v) (fderiv ℝ A z₀ 1) +
          fderiv ℝ (fderiv ℝ T) z₀ v 1) / 2)) :
    LinearMap.trace ℝ ℂ (L : ℂ →ₗ[ℝ] ℂ) = LinearMap.det (fderiv ℝ A z₀ : ℂ →ₗ[ℝ] ℂ) := by
  have hs : fderiv ℝ (fderiv ℝ T) z₀ 1 Complex.I = fderiv ℝ (fderiv ℝ T) z₀ Complex.I 1 :=
    hT.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) 1 Complex.I
  rw [trace_complex, hre, him, det_eq_cross, cross_antisymm (fderiv ℝ A z₀ Complex.I), hs]
  ring

/-- The linearization of the flat chart field. -/
lemma hasFDerivAt_cfE_zero {A : ℂ → ℂ} (hA : ContDiffAt ℝ 2 A z₀) (hA0 : A z₀ = 0) :
    HasFDerivAt (cfE A (fun _ => 0))
      ((LinearMap.det (fderiv ℝ A z₀ : ℂ →ₗ[ℝ] ℂ) / 2) • ContinuousLinearMap.id ℝ ℂ) z₀ := by
  obtain ⟨L, hL, hre, him⟩ := hasFDerivAt_cfE hA (contDiffAt_const (c := (0 : ℝ))) hA0
  convert hL using 1
  ext1 v
  have h0 : fderiv ℝ (fderiv ℝ (fun _ : ℂ => (0 : ℝ))) z₀ = 0 := by simp
  have hv := apply_eq_re_im (fderiv ℝ A z₀) v
  apply Complex.ext
  · rw [hre, h0, det_eq_cross, hv]
    simp [cross]; ring
  · rw [him, h0, det_eq_cross, hv]
    simp [cross]; ring

/-- At a zero of `cfE` with `A z₀ = 0`, `T` is critical. -/
lemma fderiv_eq_zero_of_cfE {A : ℂ → ℂ} {T : ℂ → ℝ} (hA0 : A z₀ = 0)
    (h : cfE A T z₀ = 0) : fderiv ℝ T z₀ = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [cfE, hA0, cross] at h1 h2
  ext1 v
  rw [apply_eq_re_im (fderiv ℝ T z₀) v, h1, h2]
  simp

end

end FiniteEnergyPlane

-- ===== HO1 =====

/-! Global integral curves of bounded, globally Lipschitz autonomous vector fields. -/

open Metric Set Filter Topology
open scoped NNReal

namespace FiniteEnergyPlane.ODEGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma exists_Icc (f : E → E) (L K : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ L) (hl : LipschitzWith K f)
    (x : E) (n : ℕ) : ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Icc (-(n : ℝ)) n, HasDerivWithinAt α (f (α t)) (Icc (-(n : ℝ)) n) t := by
  have h0 : (0 : ℝ) ∈ Icc (-(n : ℝ)) n := ⟨by simp, by simp⟩
  have hpl : IsPicardLindelof (fun _ => f) (⟨0, h0⟩ : Icc (-(n : ℝ)) n) x (L * n) 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro y _; exact hb y
    · exact hl.lipschitzOnWith
    · simp
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self le_rfl)

theorem exists_global (f : E → E) (L K : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ L) (hl : LipschitzWith K f)
    (x : E) : ∃ σ : ℝ → E, σ 0 = x ∧ ∀ t, HasDerivAt σ (f (σ t)) t := by
  choose α hα0 hα using exists_Icc f L K hb hl x
  have hint : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-(n : ℝ)) n → HasDerivAt (α n) (f (α n t)) t :=
    fun n t ht => (hα n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcont : ∀ n : ℕ, ContinuousOn (α n) (Icc (-(n : ℝ)) n) :=
    fun n t ht => (hα n t ht).continuousWithinAt
  have heq : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc (-(n : ℝ)) n) := by
    intro n m hnm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro t ht
      obtain ⟨h1, h2⟩ := ht
      have : t = 0 := by simp at h1 h2; linarith
      subst this; rw [hα0, hα0]
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ => univ) (K := K)
      (fun _ _ => hl.lipschitzOnWith) (t₀ := 0) ⟨by linarith, hnpos⟩ (hcont n)
      (fun t ht => hint n t ht) (fun _ _ => trivial)
      ((hcont m).mono (Icc_subset_Icc (by linarith) hnm'))
      (fun t ht => hint m t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun _ _ => trivial)
      (by rw [hα0, hα0])
  have heq' : ∀ n m : ℕ, ∀ t : ℝ, |t| ≤ (n : ℝ) → |t| ≤ (m : ℝ) → α n t = α m t := by
    intro n m t hn hm
    rcases le_total n m with h | h
    · exact heq n m h ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    · exact (heq m n h ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).symm
  refine ⟨fun t => α (⌈|t|⌉₊ + 1) t, ?_, ?_⟩
  · simp [hα0]
  intro t
  set N := ⌈|t|⌉₊ + 1 with hN
  have htN : |t| < N := by
    rw [hN]; push_cast; linarith [Nat.le_ceil |t|]
  have hloc : (fun s => α (⌈|s|⌉₊ + 1) s) =ᶠ[𝓝 t] α N := by
    have hmem : Ioo (-(N : ℝ)) N ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
    filter_upwards [hmem] with s hs
    apply heq'
    · push_cast; linarith [Nat.le_ceil |s|]
    · rw [abs_le]; exact ⟨hs.1.le, hs.2.le⟩
  have hd := hint N t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h2 : (fun s => α (⌈|s|⌉₊ + 1) s) t = α N t := hloc.eq_of_nhds
  rw [show (fun s => α (⌈|s|⌉₊ + 1) s) = fun s => α (⌈|s|⌉₊ + 1) s from rfl] at h2 ⊢
  simp only at h2 ⊢
  rw [h2]
  exact hd.congr_of_eventuallyEq hloc

end FiniteEnergyPlane.ODEGlobal

-- ===== HO2 =====

/-! Backward leaves of a vector field with a strict Lyapunov function. -/

open Metric Set Filter Topology
open scoped NNReal ContDiff

namespace FiniteEnergyPlane.ODEGlobal

/-- A smooth step: `1` on `(-∞, δ]`, `0` on `[δ', ∞)`. -/
noncomputable def step (δ δ' : ℝ) (v : ℝ) : ℝ := Real.smoothTransition ((δ' - v) / (δ' - δ))

lemma step_contDiff (δ δ' : ℝ) : ContDiff ℝ ∞ (step δ δ') := by
  unfold step
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma step_eq_one {δ δ' v : ℝ} (h : δ < δ') (hv : v ≤ δ) : step δ δ' v = 1 := by
  unfold step
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]; linarith

lemma step_eq_zero {δ δ' v : ℝ} (h : δ < δ') (hv : δ' ≤ v) : step δ δ' v = 0 := by
  unfold step
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

lemma step_nonneg (δ δ' v : ℝ) : 0 ≤ step δ δ' v := Real.smoothTransition.nonneg _

theorem leaves_of_lyapunov (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (V : ℂ → ℝ) (hV : ContDiff ℝ 1 V)
    (z₀ : ℂ) (m c δ δ' : ℝ) (hm : 0 < m) (hc : 0 < c) (hδ : δ < δ')
    (hVlow : ∀ z, m * ‖z - z₀‖ ^ 2 ≤ V z)
    (hVder : ∀ z, V z < δ' → c * V z ≤ fderiv ℝ V z (F z)) (z : ℂ) (hz : V z < δ) :
    ∃ σ : ℝ → ℂ, σ 0 = z ∧ Tendsto σ atBot (𝓝 z₀) ∧
      ∀ τ ≤ 0, V (σ τ) < δ ∧ HasDerivAt σ (F (σ τ)) τ := by
  have hV0 : ∀ z, 0 ≤ V z := fun z => le_trans (by positivity) (hVlow z)
  set G : ℂ → ℂ := fun z => step δ δ' (V z) • F z with hG
  have hGc : ContDiff ℝ 1 G :=
    (((step_contDiff δ δ').of_le (by norm_num)).comp hV).smul hF
  -- compact support
  obtain ⟨R, hR⟩ : ∃ R : ℝ, δ' ≤ m * R ^ 2 := ⟨Real.sqrt (δ' / m) + 1, by
    have h1 : 0 ≤ Real.sqrt (δ' / m) := Real.sqrt_nonneg _
    have h2 : δ' / m ≤ Real.sqrt (δ' / m) ^ 2 := by
      rcases le_total 0 (δ' / m) with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith
    rw [div_le_iff₀ hm] at h2
    nlinarith⟩
  have hsupp : HasCompactSupport G := by
    apply HasCompactSupport.intro (isCompact_closedBall z₀ |R|)
    intro y hy
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    have : δ' ≤ V y := by
      have h1 : |R| ^ 2 < ‖y - z₀‖ ^ 2 := by
        exact pow_lt_pow_left₀ hy (abs_nonneg R) two_ne_zero
      rw [sq_abs] at h1
      nlinarith [hVlow y]
    simp [hG, step_eq_zero hδ this]
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hGc.continuous
  obtain ⟨K, hK⟩ := hGc.lipschitzWith_of_hasCompactSupport hsupp (n := 1) (by norm_num) |>.imp
    fun K hK => hK
  have hC' : ∀ x, ‖G x‖ ≤ ((⟨max C 0, le_max_right _ _⟩ : ℝ≥0) : ℝ) :=
    fun x => le_trans (hC x) (le_max_left _ _)
  obtain ⟨σ, hσ0, hσ⟩ := exists_global G _ K hC' hK z
  have hVd : ∀ y, HasFDerivAt V (fderiv ℝ V y) y :=
    fun y => (hV.differentiable (by norm_num) y).hasFDerivAt
  set g : ℝ → ℝ := fun t => V (σ t) with hg
  have hgd : ∀ t, HasDerivAt g (fderiv ℝ V (σ t) (G (σ t))) t :=
    fun t => (hVd (σ t)).comp_hasDerivAt t (hσ t)
  have hgd_nonneg : ∀ t, 0 ≤ fderiv ℝ V (σ t) (G (σ t)) := by
    intro t
    simp only [hG, map_smul, smul_eq_mul]
    by_cases h : V (σ t) < δ'
    · exact mul_nonneg (step_nonneg _ _ _)
        (le_trans (mul_nonneg hc.le (hV0 _)) (hVder _ h))
    · rw [step_eq_zero hδ (not_lt.1 h), zero_mul]
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun t => (hgd t).differentiableAt)
    (fun t => by rw [(hgd t).deriv]; exact hgd_nonneg t)
  have hin : ∀ τ ≤ 0, V (σ τ) < δ := fun τ hτ => by
    have := hmono hτ
    simp only [hg, hσ0] at this
    linarith
  have hGF : ∀ τ ≤ 0, G (σ τ) = F (σ τ) := fun τ hτ => by
    simp [hG, step_eq_one hδ (hin τ hτ).le]
  -- exponential decay backwards
  set h : ℝ → ℝ := fun t => g t * Real.exp (-(c * t)) with hh
  have hhd : ∀ t, HasDerivAt h (fderiv ℝ V (σ t) (G (σ t)) * Real.exp (-(c * t)) +
      g t * (Real.exp (-(c * t)) * (-(c * 1)))) t := by
    intro t
    exact (hgd t).mul (((hasDerivAt_id t).const_mul c).neg.exp)
  have hhmono : MonotoneOn h (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
    · exact fun t _ => (hhd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hhd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hhd t).deriv, hGF t (le_of_lt ht)]
      have h1 := hVder (σ t) (lt_trans (hin t (le_of_lt ht)) hδ)
      have he := Real.exp_pos (-(c * t))
      simp only [hg]
      nlinarith
  have hdecay : ∀ τ ≤ 0, m * ‖σ τ - z₀‖ ^ 2 ≤ V z * Real.exp (c * τ) := by
    intro τ hτ
    have h1 := hhmono hτ (by simp : (0 : ℝ) ∈ Iic 0) hτ
    simp only [hh, hg, hσ0, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    have he := Real.exp_pos (c * τ)
    have h2 : V (σ τ) = V (σ τ) * Real.exp (-(c * τ)) * Real.exp (c * τ) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    calc m * ‖σ τ - z₀‖ ^ 2 ≤ V (σ τ) := hVlow _
      _ = V (σ τ) * Real.exp (-(c * τ)) * Real.exp (c * τ) := h2
      _ ≤ V z * Real.exp (c * τ) := mul_le_mul_of_nonneg_right h1 he.le
  refine ⟨σ, hσ0, ?_, fun τ hτ => ⟨hin τ hτ, by rw [← hGF τ hτ]; exact hσ τ⟩⟩
  -- convergence
  have hexp : Tendsto (fun τ => V z / m * Real.exp (c * τ)) atBot (𝓝 0) := by
    have : Tendsto (fun τ : ℝ => Real.exp (c * τ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
    simpa using this.const_mul (V z / m)
  have hsq : Tendsto (fun τ => ‖σ τ - z₀‖ ^ 2) atBot (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun τ => by positivity) _ hexp
    filter_upwards [eventually_le_atBot 0] with τ hτ
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
    exact hdecay τ hτ
  have hn : Tendsto (fun τ => ‖σ τ - z₀‖) atBot (𝓝 0) := by
    have := hsq.sqrt
    simp only [Real.sqrt_zero] at this
    refine this.congr fun τ => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

end FiniteEnergyPlane.ODEGlobal

-- ===== HD8 =====

/-!
# Holomorphic disks in the round sphere, part 8: the logarithmic cut-off

`lcut κ δ₀ w = s((log κ² - log(|w|² + δ₀)) / (log κ² - log(2δ₀)))`: equal to `1` for `|w|² ≤ δ₀`,
to `0` for `|w| ≥ κ`, with `|∇ lcut| ≤ 2M / (Λ |w|)`, `Λ = log (κ² / 2δ₀)`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq]; simp
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  exact ⟨max C 0, le_max_right _ _, fun x => le_trans (by simpa using hC x) (le_max_left _ _)⟩

/-- The log scale. -/
def lam (κ δ₀ : ℝ) : ℝ := Real.log (κ ^ 2) - Real.log (2 * δ₀)

/-- The logarithmic cut-off. -/
def lcut (κ δ₀ : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((lam κ δ₀)⁻¹ * (Real.log (κ ^ 2) - Real.log (‖w‖ ^ 2 + δ₀)))

variable {κ δ₀ : ℝ}

lemma lam_pos (hδ₀ : 0 < δ₀) (h : 2 * δ₀ < κ ^ 2) : 0 < lam κ δ₀ := by
  unfold lam; have := Real.log_lt_log (by positivity) h; linarith

lemma lcut_contDiff (hδ₀ : 0 < δ₀) : ContDiff ℝ ∞ (lcut κ δ₀) := by
  unfold lcut
  apply Real.smoothTransition.contDiff.comp
  apply contDiff_const.mul
  apply contDiff_const.sub
  apply ContDiff.log ((contDiff_norm_sq ℝ).add contDiff_const)
  intro w; positivity

lemma lcut_nonneg (w : ℂ) : 0 ≤ lcut κ δ₀ w := Real.smoothTransition.nonneg _

lemma lcut_le_one (w : ℂ) : lcut κ δ₀ w ≤ 1 := Real.smoothTransition.le_one _

lemma lcut_eq_one (hδ₀ : 0 < δ₀) (h : 2 * δ₀ < κ ^ 2) {w : ℂ} (hw : ‖w‖ ^ 2 ≤ δ₀) :
    lcut κ δ₀ w = 1 := by
  unfold lcut
  apply Real.smoothTransition.one_of_one_le
  have hl := lam_pos hδ₀ h
  rw [← div_eq_inv_mul, le_div_iff₀ hl, one_mul]
  unfold lam
  have := Real.log_le_log (by positivity) (show ‖w‖ ^ 2 + δ₀ ≤ 2 * δ₀ by linarith)
  linarith

lemma lcut_eq_zero (hδ₀ : 0 < δ₀) (h : 2 * δ₀ < κ ^ 2) {w : ℂ} (hw : κ ^ 2 ≤ ‖w‖ ^ 2 + δ₀) :
    lcut κ δ₀ w = 0 := by
  unfold lcut
  apply Real.smoothTransition.zero_of_nonpos
  have hl := lam_pos hδ₀ h
  have hκ : 0 < κ ^ 2 := by linarith
  have := Real.log_le_log hκ hw
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hl.le) (by linarith)

lemma lcut_eq_zero_of_le (hδ₀ : 0 < δ₀) (h : 2 * δ₀ < κ ^ 2) (hκ : 0 ≤ κ) {w : ℂ}
    (hw : κ ≤ ‖w‖) : lcut κ δ₀ w = 0 :=
  lcut_eq_zero hδ₀ h (by nlinarith)

/-- **The gradient bound of the logarithmic cut-off.** -/
lemma norm_fderiv_lcut_le (hδ₀ : 0 < δ₀) (h : 2 * δ₀ < κ ^ 2) {M : ℝ}
    (hM : ∀ x, |deriv Real.smoothTransition x| ≤ M) {w : ℂ} (hw : w ≠ 0) :
    ‖fderiv ℝ (lcut κ δ₀) w‖ ≤ 2 * M / (lam κ δ₀ * ‖w‖) := by
  have hl := lam_pos hδ₀ h
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 + δ₀) ((2 : ℕ) • (innerSL ℝ w).comp
      (ContinuousLinearMap.id ℝ ℂ)) w := ((hasFDerivAt_id w).norm_sq).add_const δ₀
  have hpos : ‖w‖ ^ 2 + δ₀ ≠ 0 := by positivity
  have hlog := hq.log hpos
  have hℓ := (hlog.const_sub (Real.log (κ ^ 2))).const_mul (lam κ δ₀)⁻¹
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition
      ((lam κ δ₀)⁻¹ * (Real.log (κ ^ 2) - Real.log (‖w‖ ^ 2 + δ₀))))
      ((lam κ δ₀)⁻¹ * (Real.log (κ ^ 2) - Real.log (‖w‖ ^ 2 + δ₀))) :=
    (Real.smoothTransition.contDiff (n := 1).differentiable (by norm_num) _).hasDerivAt
  have hχ := hst.comp_hasFDerivAt w hℓ
  have hχ' : HasFDerivAt (lcut κ δ₀) _ w := hχ
  rw [hχ'.fderiv]
  have hin : ‖(2 : ℕ) • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤ 2 * ‖w‖ := by
    calc ‖(2 : ℕ) • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ ℂ)‖
        ≤ (2 : ℕ) * ‖(innerSL ℝ w).comp (ContinuousLinearMap.id ℝ ℂ)‖ := norm_nsmul_le
      _ = 2 * ‖w‖ := by rw [ContinuousLinearMap.comp_id, innerSL_apply_norm]; simp
  have hkey : (‖w‖ ^ 2 + δ₀)⁻¹ * (2 * ‖w‖) ≤ 2 / ‖w‖ := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hwpos]; nlinarith
  set s := deriv Real.smoothTransition
    ((lam κ δ₀)⁻¹ * (Real.log (κ ^ 2) - Real.log (‖w‖ ^ 2 + δ₀)))
  have hs : |s| ≤ M := hM _
  calc ‖s • (lam κ δ₀)⁻¹ • -((‖w‖ ^ 2 + δ₀)⁻¹ • (2 : ℕ) • (innerSL ℝ w).comp
        (ContinuousLinearMap.id ℝ ℂ))‖
      ≤ |s| * ((lam κ δ₀)⁻¹ * ((‖w‖ ^ 2 + δ₀)⁻¹ * (2 * ‖w‖))) := by
        rw [norm_smul, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl),
          abs_of_pos (inv_pos.2 (show (0 : ℝ) < ‖w‖ ^ 2 + δ₀ by positivity))]
        gcongr
    _ ≤ M * ((lam κ δ₀)⁻¹ * (2 / ‖w‖)) := by
        gcongr
        · exact le_trans (abs_nonneg _) hs
    _ = 2 * M / (lam κ δ₀ * ‖w‖) := by field_simp

end

end FiniteEnergyPlane

-- ===== HD9 =====

/-!
# Holomorphic disks in the round sphere, part 9: the Lyapunov form of an elliptic linear map

For `L : ℂ →ℝ ℂ` with trace `t` and determinant `d`, `adj L = t - L` satisfies `adj L ∘ L = d`
(Cayley–Hamilton). `Q(w) = d |w|² + |adj L w|²` has `DQ(w)(L w) = 2 d t |w|²`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real RealInnerProductSpace

namespace FiniteEnergyPlane

noncomputable section

variable (L : ℂ →L[ℝ] ℂ)

def tr2 : ℝ := (L 1).re + (L Complex.I).im

def det2 : ℝ := cross (L 1) (L Complex.I)

def adj2 : ℂ →L[ℝ] ℂ := tr2 L • ContinuousLinearMap.id ℝ ℂ - L

lemma adj2_apply (v : ℂ) : adj2 L v = tr2 L • v - L v := rfl

lemma adj2_add (v : ℂ) : adj2 L v + L v = tr2 L • v := by rw [adj2_apply]; abel

lemma adj2_L (v : ℂ) : adj2 L (L v) = det2 L • v := by
  rw [adj2_apply]
  have h1 := apply_eq_re_im L v
  have h2 := apply_eq_re_im L (L v)
  rw [h2, h1]
  apply Complex.ext <;> simp [tr2, det2, cross] <;> ring

lemma tr2_eq : tr2 L = LinearMap.trace ℝ ℂ (L : ℂ →ₗ[ℝ] ℂ) := (trace_complex L).symm

lemma det2_eq : det2 L = LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := (det_eq_cross L).symm

/-- The Lyapunov form. -/
def lyQ (w : ℂ) : ℝ := det2 L * ‖w‖ ^ 2 + ‖adj2 L w‖ ^ 2

/-- Its derivative. -/
def lyB (w v : ℂ) : ℝ := 2 * (det2 L * ⟪w, v⟫ + ⟪adj2 L w, adj2 L v⟫)

lemma hasFDerivAt_lyQ (w : ℂ) : ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt (lyQ L) D w ∧
    ∀ v, D v = lyB L w v := by
  have h1 := ((hasFDerivAt_id w).norm_sq).const_mul (det2 L)
  have h2 := ((adj2 L).hasFDerivAt (x := w)).norm_sq
  refine ⟨_, h1.add h2, fun v => ?_⟩
  simp [lyB, innerSL_apply_apply]
  ring

lemma lyB_L (w : ℂ) : lyB L w (L w) = 2 * det2 L * tr2 L * ‖w‖ ^ 2 := by
  have h : ⟪w, L w⟫ + ⟪adj2 L w, w⟫ = tr2 L * ‖w‖ ^ 2 := by
    rw [real_inner_comm w (adj2 L w), ← inner_add_right, add_comm, adj2_add, inner_smul_right,
      real_inner_self_eq_norm_sq]
  unfold lyB
  rw [adj2_L, inner_smul_right]
  linear_combination (2 * det2 L) * h

lemma lyB_self (w : ℂ) : lyB L w w = 2 * lyQ L w := by
  unfold lyB lyQ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

lemma lyB_smul (w v : ℂ) (a : ℝ) : lyB L w (a • v) = a * lyB L w v := by
  unfold lyB; rw [map_smul, inner_smul_right, inner_smul_right]; ring

lemma lyB_add (w u v : ℂ) : lyB L w (u + v) = lyB L w u + lyB L w v := by
  unfold lyB; rw [map_add, inner_add_right, inner_add_right]; ring

lemma lyQ_ge (hd : 0 < det2 L) (w : ℂ) : det2 L * ‖w‖ ^ 2 ≤ lyQ L w := by
  unfold lyQ; nlinarith [sq_nonneg ‖adj2 L w‖]

/-- The upper constant. -/
def lyM : ℝ := |det2 L| + ‖adj2 L‖ ^ 2

lemma lyM_nonneg : 0 ≤ lyM L := by unfold lyM; positivity

lemma lyQ_le (w : ℂ) : lyQ L w ≤ lyM L * ‖w‖ ^ 2 := by
  unfold lyQ lyM
  have h1 : ‖adj2 L w‖ ≤ ‖adj2 L‖ * ‖w‖ := (adj2 L).le_opNorm w
  have h2 : ‖adj2 L w‖ ^ 2 ≤ (‖adj2 L‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : det2 L * ‖w‖ ^ 2 ≤ |det2 L| * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  nlinarith

lemma abs_lyB_le (w v : ℂ) : |lyB L w v| ≤ 2 * lyM L * ‖w‖ * ‖v‖ := by
  unfold lyB lyM
  have h1 : |⟪w, v⟫| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
  have h2 : |⟪adj2 L w, adj2 L v⟫| ≤ ‖adj2 L w‖ * ‖adj2 L v‖ := abs_real_inner_le_norm _ _
  have h3 : ‖adj2 L w‖ ≤ ‖adj2 L‖ * ‖w‖ := (adj2 L).le_opNorm w
  have h4 : ‖adj2 L v‖ ≤ ‖adj2 L‖ * ‖v‖ := (adj2 L).le_opNorm v
  have h5 : ‖adj2 L w‖ * ‖adj2 L v‖ ≤ (‖adj2 L‖ * ‖w‖) * (‖adj2 L‖ * ‖v‖) :=
    mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |det2 L * ⟪w, v⟫ + ⟪adj2 L w, adj2 L v⟫|
      ≤ 2 * (|det2 L| * (‖w‖ * ‖v‖) + ‖adj2 L w‖ * ‖adj2 L v‖) := by
        gcongr
        calc |det2 L * ⟪w, v⟫ + ⟪adj2 L w, adj2 L v⟫|
            ≤ |det2 L * ⟪w, v⟫| + |⟪adj2 L w, adj2 L v⟫| := abs_add_le _ _
          _ ≤ |det2 L| * (‖w‖ * ‖v‖) + ‖adj2 L w‖ * ‖adj2 L v‖ := by
            rw [abs_mul]; gcongr
    _ ≤ 2 * (|det2 L| * (‖w‖ * ‖v‖) + (‖adj2 L‖ * ‖w‖) * (‖adj2 L‖ * ‖v‖)) := by gcongr
    _ = 2 * (|det2 L| + ‖adj2 L‖ ^ 2) * ‖w‖ * ‖v‖ := by ring

/-- **The Lyapunov inequality along the interpolation.** For `0 ≤ χ ≤ 1`, the field
`χ (μ/2) w + (1 - χ)/2 · L w` increases `Q` at the rate `min(μ d, d t) |w|²`. -/
lemma lyB_main {μ χ : ℝ} (hμ : 0 < μ) (hd : 0 < det2 L) (ht : 0 < tr2 L)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (w : ℂ) :
    min (μ * det2 L) (det2 L * tr2 L) * ‖w‖ ^ 2 ≤
      lyB L w ((χ * μ / 2) • w + ((1 - χ) / 2) • L w) := by
  rw [lyB_add, lyB_smul, lyB_smul, lyB_self, lyB_L]
  have hq := lyQ_ge L hd w
  have hm1 : min (μ * det2 L) (det2 L * tr2 L) ≤ μ * det2 L := min_le_left _ _
  have hm2 : min (μ * det2 L) (det2 L * tr2 L) ≤ det2 L * tr2 L := min_le_right _ _
  have hw : 0 ≤ ‖w‖ ^ 2 := by positivity
  have e1 : χ * μ / 2 * (2 * lyQ L w) ≥ χ * (μ * det2 L * ‖w‖ ^ 2) := by
    have : χ * μ ≥ 0 := mul_nonneg hχ0 hμ.le
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm1 hw, mul_le_mul_of_nonneg_right hm2 hw,
    mul_nonneg hχ0 hw, mul_nonneg (sub_nonneg.2 hχ1) hw]

end

end FiniteEnergyPlane

-- ===== HD10 =====

/-!
# Holomorphic disks in the round sphere, part 10: the flattened disk

`eNew` replaces, in the graph chart near `z₀`, the angle `Θ` by `(1 - χ) Θ`, with `χ` the
logarithmic cut-off around `z₀`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma norm_le_sqrt_dot (v : V 1) : ‖v‖ ≤ Real.sqrt (dot v v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [dot_four]
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
    sq_nonneg (v 3)]

lemma norm_Uc_gm_sub {c : V 1} (hc : roundH c = 1) {a : ℂ} (ha : ‖a‖ ≤ 1) (θ₁ θ₂ : ℝ) :
    ‖Uc c (gm a θ₁) - Uc c (gm a θ₂)‖ ≤ |θ₁ - θ₂| := by
  rw [← UcL_apply, ← UcL_apply, ← map_sub, UcL_apply]
  refine le_trans (norm_le_sqrt_dot _) ?_
  rw [dot_Uc hc, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [dot_four]
  simp only [gm, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self]
  have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hs := Real.sq_sqrt h1
  have hc' := Real.one_sub_sq_div_two_le_cos (x := θ₁ - θ₂)
  rw [Real.cos_sub] at hc'
  have e1 := Real.sin_sq_add_cos_sq θ₁
  have e2 := Real.sin_sq_add_cos_sq θ₂
  have key : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤
      (θ₁ - θ₂) ^ 2 := by nlinarith
  have hk : 0 ≤ (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by positivity
  calc 0 * 0 + 0 * 0 + (Real.sqrt (1 - ‖a‖ ^ 2) * Real.cos θ₁ -
        Real.sqrt (1 - ‖a‖ ^ 2) * Real.cos θ₂) *
        (Real.sqrt (1 - ‖a‖ ^ 2) * Real.cos θ₁ - Real.sqrt (1 - ‖a‖ ^ 2) * Real.cos θ₂) +
      (Real.sqrt (1 - ‖a‖ ^ 2) * Real.sin θ₁ - Real.sqrt (1 - ‖a‖ ^ 2) * Real.sin θ₂) *
        (Real.sqrt (1 - ‖a‖ ^ 2) * Real.sin θ₁ - Real.sqrt (1 - ‖a‖ ^ 2) * Real.sin θ₂)
      = (1 - ‖a‖ ^ 2) * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by
        linear_combination ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) * hs
    _ ≤ 1 * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 hk
    _ ≤ (θ₁ - θ₂) ^ 2 := by linarith

/-- The flattened angle. -/
def Tflat (κ δ₀ : ℝ) (z₀ : ℂ) (Θ : ℂ → ℝ) (z : ℂ) : ℝ := (1 - lcut κ δ₀ (z - z₀)) * Θ z

/-- The flattened disk. -/
def eNew (e : ℂ → V 1) (z₀ : ℂ) (ρ₁ κ δ₀ : ℝ) (z : ℂ) : V 1 :=
  if dist z z₀ < ρ₁ then gG (e z₀) (chA (e z₀) e) (Tflat κ δ₀ z₀ (chT (e z₀) e)) z else e z

/-- The standing hypotheses of the construction. -/
structure Setup (e : ℂ → V 1) (z₀ : ℂ) (ρ₁ κ δ₀ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ e
  hc : roundH (e z₀) = 1
  good : ∀ z, dist z z₀ < ρ₁ →
    roundH (e z) = 1 ∧ 0 < (coordW (e z₀) (e z)).re ∧ ‖chA (e z₀) e z‖ < 1
  hδ₀ : 0 < δ₀
  hκδ : 2 * δ₀ < κ ^ 2
  hκ : 0 < κ
  hκρ : κ < ρ₁

namespace Setup

variable {e : ℂ → V 1} {z₀ : ℂ} {ρ₁ κ δ₀ : ℝ} (S : Setup e z₀ ρ₁ κ δ₀)
include S

lemma rep {z : ℂ} (hz : dist z z₀ < ρ₁) : e z = gG (e z₀) (chA (e z₀) e) (chT (e z₀) e) z :=
  eq_gG_of S.hc (S.good z hz).1 (S.good z hz).2.1

lemma chT_contDiffAt {z : ℂ} (hz : dist z z₀ < ρ₁) : ContDiffAt ℝ ∞ (chT (e z₀) e) z :=
  FiniteEnergyPlane.chT_contDiffAt _ S.smooth
    (Complex.mem_slitPlane_iff.2 (Or.inl (S.good z hz).2.1))

lemma Tflat_contDiffAt {z : ℂ} (hz : dist z z₀ < ρ₁) :
    ContDiffAt ℝ ∞ (Tflat κ δ₀ z₀ (chT (e z₀) e)) z := by
  unfold Tflat
  apply ContDiffAt.mul _ (S.chT_contDiffAt hz)
  exact contDiffAt_const.sub ((lcut_contDiff S.hδ₀).contDiffAt.comp z
    (contDiffAt_id.sub contDiffAt_const))

lemma Tflat_eq_of_far {z : ℂ} (hz : κ ≤ dist z z₀) :
    Tflat κ δ₀ z₀ (chT (e z₀) e) z = chT (e z₀) e z := by
  unfold Tflat
  rw [lcut_eq_zero_of_le S.hδ₀ S.hκδ S.hκ.le (by rwa [← dist_eq_norm])]
  ring

lemma Tflat_eq_zero_near {z : ℂ} (hz : ‖z - z₀‖ ^ 2 ≤ δ₀) :
    Tflat κ δ₀ z₀ (chT (e z₀) e) z = 0 := by
  unfold Tflat; rw [lcut_eq_one S.hδ₀ S.hκδ hz]; ring

lemma eNew_of_lt {z : ℂ} (hz : dist z z₀ < ρ₁) :
    eNew e z₀ ρ₁ κ δ₀ z = gG (e z₀) (chA (e z₀) e) (Tflat κ δ₀ z₀ (chT (e z₀) e)) z := by
  simp [eNew, hz]

lemma eNew_of_far {z : ℂ} (hz : κ ≤ dist z z₀) : eNew e z₀ ρ₁ κ δ₀ z = e z := by
  by_cases h : dist z z₀ < ρ₁
  · rw [S.eNew_of_lt h, S.rep h]; unfold gG; rw [S.Tflat_eq_of_far hz]
  · simp [eNew, h]

lemma eNew_eventuallyEq_far {z : ℂ} (hz : κ < dist z z₀) :
    eNew e z₀ ρ₁ κ δ₀ =ᶠ[𝓝 z] e := by
  have : ∀ᶠ w in 𝓝 z, κ < dist w z₀ :=
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hz)
  filter_upwards [this] with w hw using S.eNew_of_far hw.le

lemma eNew_eventuallyEq_near {z : ℂ} (hz : dist z z₀ < ρ₁) :
    eNew e z₀ ρ₁ κ δ₀ =ᶠ[𝓝 z] gG (e z₀) (chA (e z₀) e) (Tflat κ δ₀ z₀ (chT (e z₀) e)) := by
  have : ∀ᶠ w in 𝓝 z, dist w z₀ < ρ₁ :=
    (continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds hz)
  filter_upwards [this] with w hw using S.eNew_of_lt hw

lemma contDiffAt_gG_near {z : ℂ} (hz : dist z z₀ < ρ₁) :
    ContDiffAt ℝ ∞ (gG (e z₀) (chA (e z₀) e) (Tflat κ δ₀ z₀ (chT (e z₀) e))) z :=
  contDiffAt_gG (chA_contDiff _ S.smooth).contDiffAt (S.Tflat_contDiffAt hz) (S.good z hz).2.2

lemma eNew_contDiff : ContDiff ℝ ∞ (eNew e z₀ ρ₁ κ δ₀) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : dist z z₀ < ρ₁
  · exact (S.contDiffAt_gG_near hz).congr_of_eventuallyEq (S.eNew_eventuallyEq_near hz)
  · exact S.smooth.contDiffAt.congr_of_eventuallyEq
      (S.eNew_eventuallyEq_far (lt_of_lt_of_le S.hκρ (not_lt.1 hz)))

lemma eNew_z₀ : eNew e z₀ ρ₁ κ δ₀ z₀ = e z₀ := by
  have h0 : dist z₀ z₀ < ρ₁ := by rw [dist_self]; exact lt_trans S.hκ S.hκρ
  rw [S.eNew_of_lt h0]
  conv_rhs => rw [S.rep h0]
  unfold gG
  rw [S.Tflat_eq_zero_near (by simp; exact S.hδ₀.le), chT_self S.hc]

lemma roundH_eNew {z : ℂ} (hz : dist z z₀ < ρ₁) : roundH (eNew e z₀ ρ₁ κ δ₀ z) = 1 := by
  rw [S.eNew_of_lt hz]; unfold gG
  rw [roundH_Uc S.hc, roundH_gm (S.good z hz).2.2.le]

lemma coordA_eNew {z : ℂ} (hz : dist z z₀ < ρ₁) :
    coordA (e z₀) (eNew e z₀ ρ₁ κ δ₀ z) = chA (e z₀) e z := by
  rw [S.eNew_of_lt hz]; unfold gG; rw [coordA_Uc_gm S.hc]

lemma norm_eNew_sub {z : ℂ} (hz : dist z z₀ < ρ₁) :
    ‖eNew e z₀ ρ₁ κ δ₀ z - e z‖ ≤ |chT (e z₀) e z| := by
  rw [S.eNew_of_lt hz, S.rep hz]
  unfold gG
  refine le_trans (norm_Uc_gm_sub S.hc (S.good z hz).2.2.le _ _) ?_
  unfold Tflat
  have h0 := lcut_nonneg (κ := κ) (δ₀ := δ₀) (z - z₀)
  have h1 := lcut_le_one (κ := κ) (δ₀ := δ₀) (z - z₀)
  rw [show (1 - lcut κ δ₀ (z - z₀)) * chT (e z₀) e z - chT (e z₀) e z =
    -(lcut κ δ₀ (z - z₀) * chT (e z₀) e z) by ring, abs_neg, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

end Setup

end

end FiniteEnergyPlane

-- ===== HD11 =====

/-!
# Holomorphic disks in the round sphere, part 11: the characteristic field of the flattened disk

Near `z₀`, `charField eNew ≈ χ (μ/2) w + (1 - χ) L₀ w` with error `η |w|`: the two chart fields are
`o(w)`-close to their linearizations, and the cut-off term is `|Θ| |∇χ| ≤ CΘ |w|² · 2M/(Λ |w|)`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

/-- The estimates of the construction. -/
structure Est (e : ℂ → V 1) (z₀ : ℂ) (ρ₁ κ δ₀ μ η CΘ M : ℝ) (L₀ : ℂ →L[ℝ] ℂ) : Prop where
  S : Setup e z₀ ρ₁ κ δ₀
  hΘ : ∀ z, dist z z₀ < ρ₁ → |chT (e z₀) e z| ≤ CΘ * ‖z - z₀‖ ^ 2
  hE0 : ∀ z, dist z z₀ < ρ₁ →
    ‖cfE (chA (e z₀) e) (fun _ => 0) z - (μ / 2) • (z - z₀)‖ ≤ η / 2 * ‖z - z₀‖
  hE1 : ∀ z, dist z z₀ < ρ₁ →
    ‖cfE (chA (e z₀) e) (chT (e z₀) e) z - L₀ (z - z₀)‖ ≤ η / 2 * ‖z - z₀‖
  hM : ∀ x, |deriv Real.smoothTransition x| ≤ M
  hM0 : 0 ≤ M
  hCΘ : 0 ≤ CΘ
  hlam : 2 * M * CΘ ≤ η / 2 * lam κ δ₀

namespace Est

variable {e : ℂ → V 1} {z₀ : ℂ} {ρ₁ κ δ₀ μ η CΘ M : ℝ} {L₀ : ℂ →L[ℝ] ℂ}
  (E : Est e z₀ ρ₁ κ δ₀ μ η CΘ M L₀)
include E

lemma charField_eNew {z : ℂ} (hz : dist z z₀ < ρ₁) :
    charField (eNew e z₀ ρ₁ κ δ₀) z =
      cfE (chA (e z₀) e) (Tflat κ δ₀ z₀ (chT (e z₀) e)) z := by
  rw [charField_congr (E.S.eNew_eventuallyEq_near hz)]
  apply charField_gG_cfE E.S.hc ((chA_contDiff _ E.S.smooth).differentiable (by simp) z)
    ((E.S.Tflat_contDiffAt hz).differentiableAt (by simp)) (E.S.good z hz).2.2
    ((E.S.contDiffAt_gG_near hz).differentiableAt (by simp))

/-- The decomposition of the flattened chart field. -/
lemma cfE_Tflat {z : ℂ} (hz : dist z z₀ < ρ₁) :
    cfE (chA (e z₀) e) (Tflat κ δ₀ z₀ (chT (e z₀) e)) z =
      lcut κ δ₀ (z - z₀) • cfE (chA (e z₀) e) (fun _ => 0) z +
      (1 - lcut κ δ₀ (z - z₀)) • cfE (chA (e z₀) e) (chT (e z₀) e) z -
      ((1 - ‖chA (e z₀) e z‖ ^ 2) / 2 * chT (e z₀) e z) •
        (⟨fderiv ℝ (lcut κ δ₀) (z - z₀) Complex.I, -fderiv ℝ (lcut κ δ₀) (z - z₀) 1⟩ : ℂ) := by
  have hχ : HasFDerivAt (fun z => lcut κ δ₀ (z - z₀)) (fderiv ℝ (lcut κ δ₀) (z - z₀)) z := by
    have h := ((lcut_contDiff (κ := κ) E.S.hδ₀).differentiable (by simp) (z - z₀)).hasFDerivAt
    have h2 := h.comp z ((hasFDerivAt_id z).sub_const z₀)
    simp only [ContinuousLinearMap.comp_id, id] at h2
    exact h2
  have hΘ : HasFDerivAt (chT (e z₀) e) (fderiv ℝ (chT (e z₀) e) z) z :=
    ((E.S.chT_contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
  have hT : fderiv ℝ (Tflat κ δ₀ z₀ (chT (e z₀) e)) z =
      (1 - lcut κ δ₀ (z - z₀)) • fderiv ℝ (chT (e z₀) e) z -
        chT (e z₀) e z • fderiv ℝ (lcut κ δ₀) (z - z₀) := by
    have h := ((hasFDerivAt_const (1 : ℝ) z).sub hχ).mul hΘ
    have h' : HasFDerivAt (Tflat κ δ₀ z₀ (chT (e z₀) e)) _ z := h
    rw [h'.fderiv]
    ext1 v; simp; ring
  have h0 : fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z = 0 := by simp
  apply Complex.ext
  · simp only [cfE, hT, h0, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
    ring
  · simp only [cfE, hT, h0, Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
    ring

/-- **The approximation of the characteristic field of `eNew`.** -/
theorem charField_eNew_approx {z : ℂ} (hz : dist z z₀ < ρ₁) :
    ‖charField (eNew e z₀ ρ₁ κ δ₀) z -
        ((lcut κ δ₀ (z - z₀) * μ / 2) • (z - z₀) + (1 - lcut κ δ₀ (z - z₀)) • L₀ (z - z₀))‖ ≤
      η * ‖z - z₀‖ := by
  rw [E.charField_eNew hz, E.cfE_Tflat hz]
  set χ := lcut κ δ₀ (z - z₀) with hχdef
  have hχ0 : 0 ≤ χ := lcut_nonneg _
  have hχ1 : χ ≤ 1 := lcut_le_one _
  set D := fderiv ℝ (lcut κ δ₀) (z - z₀)
  set a := cfE (chA (e z₀) e) (fun _ => 0) z
  set b := cfE (chA (e z₀) e) (chT (e z₀) e) z
  set Θz := chT (e z₀) e z
  set r := 1 - ‖chA (e z₀) e z‖ ^ 2
  have hr0 : 0 ≤ r := by have := (E.S.good z hz).2.2; nlinarith [norm_nonneg (chA (e z₀) e z)]
  have hr1 : r ≤ 1 := by simp only [r]; nlinarith [norm_nonneg (chA (e z₀) e z)]
  have hsplit : χ • a + (1 - χ) • b - (r / 2 * Θz) • (⟨D Complex.I, -D 1⟩ : ℂ) -
      ((χ * μ / 2) • (z - z₀) + (1 - χ) • L₀ (z - z₀)) =
      χ • (a - (μ / 2) • (z - z₀)) + (1 - χ) • (b - L₀ (z - z₀)) -
        (r / 2 * Θz) • (⟨D Complex.I, -D 1⟩ : ℂ) := by
    module
  rw [hsplit]
  have h1 : ‖χ • (a - (μ / 2) • (z - z₀))‖ ≤ χ * (η / 2 * ‖z - z₀‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ0]
    exact mul_le_mul_of_nonneg_left (E.hE0 z hz) hχ0
  have h2 : ‖(1 - χ) • (b - L₀ (z - z₀))‖ ≤ (1 - χ) * (η / 2 * ‖z - z₀‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hχ1)]
    exact mul_le_mul_of_nonneg_left (E.hE1 z hz) (sub_nonneg.2 hχ1)
  have hD : ‖(⟨D Complex.I, -D 1⟩ : ℂ)‖ ≤ 2 * ‖D‖ := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    have hI : |D Complex.I| ≤ ‖D‖ := by
      have := D.le_opNorm Complex.I; simpa using this
    have h1' : |D 1| ≤ ‖D‖ := by
      have := D.le_opNorm 1; simpa using this
    simp only [abs_neg]; linarith
  have h3 : ‖(r / 2 * Θz) • (⟨D Complex.I, -D 1⟩ : ℂ)‖ ≤ η / 2 * ‖z - z₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hr0, abs_two]
    by_cases hw : z - z₀ = 0
    · have hzz : z = z₀ := sub_eq_zero.1 hw
      have : Θz = 0 := by simp only [Θz, hzz]; exact chT_self E.S.hc
      rw [this, abs_zero]; simp [hw]
    · have hwpos : 0 < ‖z - z₀‖ := norm_pos_iff.2 hw
      have hDb := norm_fderiv_lcut_le E.S.hδ₀ E.S.hκδ E.hM hw
      have hl := lam_pos E.S.hδ₀ E.S.hκδ
      have hΘb := E.hΘ z hz
      have hA : r / 2 * |Θz| ≤ 1 / 2 * (CΘ * ‖z - z₀‖ ^ 2) :=
        mul_le_mul (by linarith) hΘb (abs_nonneg _) (by norm_num)
      have hB : ‖(⟨D Complex.I, -D 1⟩ : ℂ)‖ ≤ 2 * (2 * M / (lam κ δ₀ * ‖z - z₀‖)) :=
        le_trans hD (by linarith)
      calc r / 2 * |Θz| * ‖(⟨D Complex.I, -D 1⟩ : ℂ)‖
          ≤ 1 / 2 * (CΘ * ‖z - z₀‖ ^ 2) * (2 * (2 * M / (lam κ δ₀ * ‖z - z₀‖))) :=
            mul_le_mul hA hB (norm_nonneg _) (by have := E.hCΘ; positivity)
        _ = 2 * M * CΘ / lam κ δ₀ * ‖z - z₀‖ := by field_simp
        _ ≤ η / 2 * ‖z - z₀‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [div_le_iff₀ hl]; exact E.hlam
  calc ‖χ • (a - (μ / 2) • (z - z₀)) + (1 - χ) • (b - L₀ (z - z₀)) -
        (r / 2 * Θz) • (⟨D Complex.I, -D 1⟩ : ℂ)‖
      ≤ ‖χ • (a - (μ / 2) • (z - z₀))‖ + ‖(1 - χ) • (b - L₀ (z - z₀))‖ +
        ‖(r / 2 * Θz) • (⟨D Complex.I, -D 1⟩ : ℂ)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ χ * (η / 2 * ‖z - z₀‖) + (1 - χ) * (η / 2 * ‖z - z₀‖) + η / 2 * ‖z - z₀‖ := by
        gcongr
    _ = η * ‖z - z₀‖ := by ring

end Est

end

end FiniteEnergyPlane

-- ===== HD12 =====

/-!
# Holomorphic disks in the round sphere, part 12: the Lyapunov argument for the flattened disk
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma lyQ_contDiff (L : ℂ →L[ℝ] ℂ) : ContDiff ℝ ∞ (lyQ L) := by
  unfold lyQ
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add ((contDiff_norm_sq ℝ).comp (adj2 L).contDiff)

namespace Est

variable {e : ℂ → V 1} {z₀ : ℂ} {ρ₁ κ δ₀ μ η CΘ M : ℝ} {L₀ : ℂ →L[ℝ] ℂ}
  (E : Est e z₀ ρ₁ κ δ₀ μ η CΘ M L₀)
include E

/-- The Lyapunov rate. -/
def rate (μ : ℝ) (L₀ : ℂ →L[ℝ] ℂ) : ℝ :=
  min (μ * det2 ((2 : ℝ) • L₀)) (det2 ((2 : ℝ) • L₀) * tr2 ((2 : ℝ) • L₀))

lemma lyap_ineq (hμ : 0 < μ) (hd : 0 < det2 ((2 : ℝ) • L₀)) (ht : 0 < tr2 ((2 : ℝ) • L₀))
    (hη : 2 * lyM ((2 : ℝ) • L₀) * η ≤ rate μ L₀ / 2) {z : ℂ} (hz : dist z z₀ < ρ₁) :
    rate μ L₀ / 2 * ‖z - z₀‖ ^ 2 ≤
      lyB ((2 : ℝ) • L₀) (z - z₀) (charField (eNew e z₀ ρ₁ κ δ₀) z) := by
  set L₁ := (2 : ℝ) • L₀
  set w := z - z₀
  set χ := lcut κ δ₀ w
  set main := (χ * μ / 2) • w + ((1 - χ) / 2) • L₁ w
  have hmain : main = (χ * μ / 2) • w + (1 - χ) • L₀ w := by
    simp only [main, L₁, ContinuousLinearMap.smul_apply, smul_smul]; congr 2; ring
  have happ := E.charField_eNew_approx hz
  rw [← hmain] at happ
  set err := charField (eNew e z₀ ρ₁ κ δ₀) z - main
  have hF : charField (eNew e z₀ ρ₁ κ δ₀) z = main + err := by simp [err]
  rw [hF, lyB_add]
  have h1 := lyB_main L₁ hμ hd ht (lcut_nonneg (κ := κ) (δ₀ := δ₀) w)
    (lcut_le_one (κ := κ) (δ₀ := δ₀) w) w
  have h2 := abs_lyB_le L₁ w err
  have h3 : 2 * lyM L₁ * ‖w‖ * ‖err‖ ≤ 2 * lyM L₁ * ‖w‖ * (η * ‖w‖) :=
    mul_le_mul_of_nonneg_left happ (by have := lyM_nonneg L₁; positivity)
  have h4 : 2 * lyM L₁ * ‖w‖ * (η * ‖w‖) ≤ rate μ L₀ / 2 * ‖w‖ ^ 2 := by
    have : 2 * lyM L₁ * ‖w‖ * (η * ‖w‖) = (2 * lyM L₁ * η) * ‖w‖ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hη (by positivity)
  have h5 := neg_abs_le (lyB L₁ w err)
  unfold rate at h4 ⊢
  linarith

lemma charField_eNew_z₀ : charField (eNew e z₀ ρ₁ κ δ₀) z₀ = 0 := by
  have h0 : dist z₀ z₀ < ρ₁ := by rw [dist_self]; exact lt_trans E.S.hκ E.S.hκρ
  have h := E.charField_eNew_approx h0
  simp only [sub_self, norm_zero, mul_zero, smul_zero, map_zero, add_zero, sub_zero] at h
  exact norm_le_zero_iff.1 h

/-- The only zero near `z₀`. -/
lemma charField_eNew_eq_zero_iff (hμ : 0 < μ) (hd : 0 < det2 ((2 : ℝ) • L₀))
    (ht : 0 < tr2 ((2 : ℝ) • L₀)) (hη : 2 * lyM ((2 : ℝ) • L₀) * η ≤ rate μ L₀ / 2)
    {z : ℂ} (hz : dist z z₀ < ρ₁) : charField (eNew e z₀ ρ₁ κ δ₀) z = 0 ↔ z = z₀ := by
  constructor
  · intro h0
    have h := E.lyap_ineq hμ hd ht hη hz
    rw [h0, show lyB ((2 : ℝ) • L₀) (z - z₀) 0 = 0 by simp [lyB]] at h
    have hr : 0 < rate μ L₀ := lt_min (mul_pos hμ hd) (mul_pos hd ht)
    have : ‖z - z₀‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖z - z₀‖ = 0 := by nlinarith [norm_nonneg (z - z₀)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · rintro rfl; exact E.charField_eNew_z₀

/-- **All leaves through the Lyapunov ellipse issue from `z₀`.** -/
theorem leavesIssueFrom (hμ : 0 < μ) (hd : 0 < det2 ((2 : ℝ) • L₀))
    (ht : 0 < tr2 ((2 : ℝ) • L₀)) (hη : 2 * lyM ((2 : ℝ) • L₀) * η ≤ rate μ L₀ / 2)
    {δ : ℝ} (hδ : 0 < δ) (hδρ : 2 * δ ≤ det2 ((2 : ℝ) • L₀) * ρ₁ ^ 2) :
    LeavesIssueFrom (eNew e z₀ ρ₁ κ δ₀) z₀ {z | lyQ ((2 : ℝ) • L₀) (z - z₀) < δ} := by
  set L₁ := (2 : ℝ) • L₀
  have hF : ContDiff ℝ 1 (charField (eNew e z₀ ρ₁ κ δ₀)) :=
    (contDiff_charField _ E.S.eNew_contDiff).of_le (by simp)
  have hV : ContDiff ℝ 1 (fun z => lyQ L₁ (z - z₀)) :=
    ((lyQ_contDiff L₁).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
  have hlyM : 0 < lyM L₁ := by
    unfold lyM; have := abs_pos.2 hd.ne'; positivity
  have hr : 0 < rate μ L₀ := lt_min (mul_pos hμ hd) (mul_pos hd ht)
  have hin : ∀ z, lyQ L₁ (z - z₀) < 2 * δ → dist z z₀ < ρ₁ := by
    intro z hz
    have h1 := lyQ_ge L₁ hd (z - z₀)
    have h2 : det2 L₁ * ‖z - z₀‖ ^ 2 < det2 L₁ * ρ₁ ^ 2 := by linarith
    have h3 : ‖z - z₀‖ ^ 2 < ρ₁ ^ 2 := lt_of_mul_lt_mul_left h2 hd.le
    have hρ : 0 < ρ₁ := lt_trans E.S.hκ E.S.hκρ
    rw [dist_eq_norm]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 h3
  have hder : ∀ y, lyQ L₁ (y - z₀) < 2 * δ →
      rate μ L₀ / 2 / lyM L₁ * lyQ L₁ (y - z₀) ≤
        fderiv ℝ (fun z => lyQ L₁ (z - z₀)) y (charField (eNew e z₀ ρ₁ κ δ₀) y) := by
    intro y hy
    have hy' := hin y hy
    obtain ⟨D, hD, hDv⟩ := hasFDerivAt_lyQ L₁ (y - z₀)
    have hfd : fderiv ℝ (fun z => lyQ L₁ (z - z₀)) y = D := by
      rw [fderiv_comp_sub (f := lyQ L₁) z₀, hD.fderiv]
    rw [hfd, hDv]
    have h1 := E.lyap_ineq hμ hd ht hη hy'
    have h2 := lyQ_le L₁ (y - z₀)
    have h3 : rate μ L₀ / 2 / lyM L₁ * lyQ L₁ (y - z₀) ≤ rate μ L₀ / 2 * ‖y - z₀‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlyM]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ rate μ L₀ / 2 by positivity)
      linarith
    linarith
  intro z hz
  obtain ⟨σ, hσ0, hσt, hσ⟩ := ODEGlobal.leaves_of_lyapunov (charField (eNew e z₀ ρ₁ κ δ₀)) hF
    (fun z => lyQ L₁ (z - z₀)) hV z₀ (det2 L₁) (rate μ L₀ / 2 / lyM L₁) δ (2 * δ) hd
    (by positivity) (by linarith) (fun z => lyQ_ge L₁ hd (z - z₀)) hder z hz
  exact ⟨σ, hσ0, hσt, fun τ hτ => ⟨(hσ τ hτ).1, (hσ τ hτ).2.hasDerivWithinAt⟩⟩

/-- Near `z₀` the flattened disk is the flat chart. -/
lemma charField_eNew_eventuallyEq :
    charField (eNew e z₀ ρ₁ κ δ₀) =ᶠ[𝓝 z₀] cfE (chA (e z₀) e) (fun _ => 0) := by
  have hρ : 0 < ρ₁ := lt_trans E.S.hκ E.S.hκρ
  have hb : ball z₀ (min ρ₁ (Real.sqrt δ₀)) ∈ 𝓝 z₀ :=
    ball_mem_nhds _ (lt_min hρ (Real.sqrt_pos.2 E.S.hδ₀))
  filter_upwards [hb] with z hz
  have hz1 : dist z z₀ < ρ₁ := lt_of_lt_of_le hz (min_le_left _ _)
  rw [E.charField_eNew hz1]
  have hT : Tflat κ δ₀ z₀ (chT (e z₀) e) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    apply E.S.Tflat_eq_zero_near
    have : ‖y - z₀‖ < Real.sqrt δ₀ := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hy (min_le_right _ _)
    have h0 : 0 ≤ ‖y - z₀‖ := norm_nonneg _
    have := pow_lt_pow_left₀ this h0 two_ne_zero
    rw [Real.sq_sqrt E.S.hδ₀.le] at this
    exact this.le
  unfold cfE
  rw [hT.fderiv_eq]

/-- **`z₀` is a positive nicely elliptic zero of the flattened disk.** -/
theorem nicelyElliptic (hμ : 0 < μ)
    (hμA : μ = LinearMap.det (fderiv ℝ (chA (e z₀) e) z₀ : ℂ →ₗ[ℝ] ℂ)) :
    IsNicelyEllipticZero (eNew e z₀ ρ₁ κ δ₀) z₀ ∧ charTrace (eNew e z₀ ρ₁ κ δ₀) z₀ = μ := by
  have hA2 : ContDiffAt ℝ 2 (chA (e z₀) e) z₀ :=
    ((chA_contDiff _ E.S.smooth).of_le (by norm_cast)).contDiffAt
  have hD := hasFDerivAt_cfE_zero hA2 (chA_self E.S.hc)
  rw [← hμA] at hD
  have hfd : fderiv ℝ (charField (eNew e z₀ ρ₁ κ δ₀)) z₀ =
      (μ / 2) • ContinuousLinearMap.id ℝ ℂ := by
    rw [E.charField_eNew_eventuallyEq.fderiv_eq, hD.fderiv]
  have htr : charTrace (eNew e z₀ ρ₁ κ δ₀) z₀ = μ := by
    unfold charTrace; rw [hfd, trace_complex]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Complex.smul_re,
      Complex.smul_im, Complex.one_re, Complex.I_im, smul_eq_mul]
    ring
  have hdt : charDet (eNew e z₀ ρ₁ κ δ₀) z₀ = (μ / 2) ^ 2 := by
    unfold charDet; rw [hfd, det_eq_cross]; simp [cross]; ring
  refine ⟨⟨E.charField_eNew_z₀, ?_, ?_⟩, htr⟩
  · rw [hdt]; positivity
  · rw [hdt, htr]; nlinarith

end Est

end

end FiniteEnergyPlane

-- ===== HD13 =====

/-!
# Holomorphic disks in the round sphere, part 13: the inverse of the chart

`A` with `det DA(z₀) > 0` is injective near `z₀`, and has a `C¹` (global) map `φ` that inverts it
near `A z₀ = 0`, with `det Dφ(0) > 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

/-- An invertible real-linear map of `ℂ` as an equivalence. -/
def toCLE (M : ℂ →L[ℝ] ℂ) (h : LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (LinearMap.equivOfDetNeZero (M : ℂ →ₗ[ℝ] ℂ) h).toContinuousLinearEquiv

lemma toCLE_coe (M : ℂ →L[ℝ] ℂ) (h : LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    (toCLE M h : ℂ →L[ℝ] ℂ) = M := by
  ext1 v; rfl

lemma continuous_det_fderiv {A : ℂ → ℂ} (hA : ContDiff ℝ ∞ A) :
    Continuous fun z => LinearMap.det (fderiv ℝ A z : ℂ →ₗ[ℝ] ℂ) := by
  have hc : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by simp)
  simp_rw [det_eq_cross]
  unfold cross
  have h1 : Continuous fun z => fderiv ℝ A z 1 := hc.clm_apply continuous_const
  have h2 : Continuous fun z => fderiv ℝ A z Complex.I := hc.clm_apply continuous_const
  fun_prop

/-- **The inverse chart.** -/
theorem exists_inverse_chart {A : ℂ → ℂ} (hA : ContDiff ℝ ∞ A) {z₀ : ℂ} (hA0 : A z₀ = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ A z₀ : ℂ →ₗ[ℝ] ℂ)) :
    ∃ ρA > 0, Set.InjOn A (ball z₀ ρA) ∧
      (∀ z ∈ ball z₀ ρA, 0 < LinearMap.det (fderiv ℝ A z : ℂ →ₗ[ℝ] ℂ)) ∧
      ∃ ρB > 0, ∃ φ : ℂ → ℂ, ContDiff ℝ 1 φ ∧ φ 0 = z₀ ∧ Set.InjOn φ (ball 0 ρB) ∧
        0 < LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ) ∧
        ∀ a ∈ ball (0 : ℂ) ρB, A (φ a) = a ∧ φ a ∈ ball z₀ ρA := by
  set M := fderiv ℝ A z₀
  have hM : HasFDerivAt A (toCLE M hdet.ne' : ℂ →L[ℝ] ℂ) z₀ := by
    rw [toCLE_coe]; exact (hA.differentiable (by simp) z₀).hasFDerivAt
  set Φ := (hA.contDiffAt (x := z₀)).toOpenPartialHomeomorph A hM (by simp)
  have hΦ : (Φ : ℂ → ℂ) = A := rfl
  have hsrc : z₀ ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have htgt : (0 : ℂ) ∈ Φ.target := by
    rw [← hA0]; exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
  set O := {z | 0 < LinearMap.det (fderiv ℝ A z : ℂ →ₗ[ℝ] ℂ)}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_det_fderiv hA)
  obtain ⟨ρA, hρA, hball⟩ := Metric.isOpen_iff.1 (Φ.open_source.inter hO) z₀ ⟨hsrc, hdet⟩
  have hsymm0 : Φ.symm 0 = z₀ := by
    rw [← hA0]; exact Φ.left_inv hsrc
  -- the inverse near `0`
  have hcont : ContinuousAt Φ.symm 0 := Φ.continuousAt_symm htgt
  have hpre : Φ.symm ⁻¹' ball z₀ ρA ∈ 𝓝 (0 : ℂ) :=
    hcont.preimage_mem_nhds (by rw [hsymm0]; exact ball_mem_nhds _ hρA)
  obtain ⟨ρB', hρB', hB⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hpre
    (Φ.open_target.mem_nhds htgt))
  have hinv : ∀ a ∈ ball (0 : ℂ) ρB', A (Φ.symm a) = a ∧ Φ.symm a ∈ ball z₀ ρA ∧
      ContDiffAt ℝ ∞ Φ.symm a := by
    intro a ha
    have h1 := (hB ha).1
    have h2 := (hB ha).2
    refine ⟨Φ.right_inv h2, h1, ?_⟩
    have hd : 0 < LinearMap.det (fderiv ℝ A (Φ.symm a) : ℂ →ₗ[ℝ] ℂ) := (hball h1).2
    apply Φ.contDiffAt_symm h2 (f₀' := toCLE _ hd.ne')
    · rw [toCLE_coe]; exact (hA.differentiable (by simp) _).hasFDerivAt
    · exact hA.contDiffAt
  -- the global extension
  let β : ContDiffBump (0 : ℂ) := ⟨ρB' / 4, ρB' / 2, by positivity, by linarith⟩
  set φ : ℂ → ℂ := fun a => z₀ + β a • (Φ.symm a - z₀) with hφ
  have hφeq : ∀ a ∈ closedBall (0 : ℂ) (ρB' / 4), φ a = Φ.symm a := by
    intro a ha
    simp only [hφ, β.one_of_mem_closedBall ha, one_smul]; abel
  have hφc : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases ha : a ∈ ball (0 : ℂ) ρB'
    · exact (contDiffAt_const.add ((β.contDiff.contDiffAt).smul
        ((hinv a ha).2.2.sub contDiffAt_const))).of_le (by simp)
    · have hn : a ∉ tsupport β := by
        rw [β.tsupport_eq]
        intro h
        apply ha
        exact lt_of_le_of_lt (mem_closedBall.1 h) (by simp [β]; linarith)
      have hev : φ =ᶠ[𝓝 a] fun _ => z₀ := by
        filter_upwards [(isOpen_compl_iff.2 (isClosed_tsupport β)).mem_nhds hn] with b hb
        simp only [hφ, image_eq_zero_of_notMem_tsupport hb, zero_smul, add_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨ρA, hρA, ?_, fun z hz => (hball hz).2, ρB' / 4, by positivity, φ, hφc, ?_, ?_, ?_, ?_⟩
  · exact Φ.injOn.mono fun z hz => (hball hz).1
  · rw [hφeq 0 (by simp; positivity), hsymm0]
  · intro a ha b hb hab
    have ha' : a ∈ ball (0 : ℂ) ρB' := mem_ball.2 (lt_trans (mem_ball.1 ha) (by linarith))
    have hb' : b ∈ ball (0 : ℂ) ρB' := mem_ball.2 (lt_trans (mem_ball.1 hb) (by linarith))
    rw [hφeq a (ball_subset_closedBall ha), hφeq b (ball_subset_closedBall hb)] at hab
    exact Φ.symm.injOn (hB ha').2 (hB hb').2 hab
  · have hev : φ =ᶠ[𝓝 0] Φ.symm := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < ρB' / 4 by positivity)] with a ha
      exact hφeq a (ball_subset_closedBall ha)
    have hd : HasFDerivAt Φ.symm ((toCLE M hdet.ne').symm : ℂ →L[ℝ] ℂ) 0 := by
      apply Φ.hasFDerivAt_symm htgt
      rw [hsymm0]; exact hM
    rw [hev.fderiv_eq, hd.fderiv]
    have := ContinuousLinearEquiv.det_coe_symm (toCLE M hdet.ne')
    simp only [ContinuousLinearMap.det] at this
    rw [this, toCLE_coe]
    exact inv_pos.2 hdet
  · intro a ha
    have ha' : a ∈ ball (0 : ℂ) ρB' := mem_ball.2 (lt_trans (mem_ball.1 ha) (by linarith))
    rw [hφeq a (ball_subset_closedBall ha)]
    exact ⟨(hinv a ha').1, (hinv a ha').2.1⟩

end

end FiniteEnergyPlane

-- ===== HD14 =====

/-!
# Holomorphic disks in the round sphere, part 14: the flat holomorphic disk

`uDisk c s ζ = Uc c (s ζ, √(1 - s²))` is complex-affine in the frame, hence `j0`-holomorphic, and
its boundary circle lies on the flat piece `Uc c (gm a 0)`, `|a| = s`, of the round sphere.
-/

open Set Filter Topology Metric
open scoped ContDiff Real ENNReal

namespace FiniteEnergyPlane

noncomputable section

/-- The flat disk. -/
def uDisk (c : V 1) (s : ℝ) (ζ : ℂ) : V 1 :=
  Uc c (ζ.re • (s • ![1, 0, 0, 0] : V 1) + ζ.im • (s • ![0, 1, 0, 0] : V 1) +
    ![0, 0, Real.sqrt (1 - s ^ 2), 0])

/-- The linear part of the flat disk. -/
def uLin (c : V 1) (s : ℝ) : ℂ →L[ℝ] V 1 :=
  (UcL c).comp ((Complex.reCLM.smulRight (s • ![1, 0, 0, 0] : V 1)) +
    (Complex.imCLM.smulRight (s • ![0, 1, 0, 0] : V 1)))

lemma uDisk_apply (c : V 1) (s : ℝ) (ζ : ℂ) :
    uDisk c s ζ = Uc c ![s * ζ.re, s * ζ.im, Real.sqrt (1 - s ^ 2), 0] := by
  unfold uDisk; congr 1; ext k; fin_cases k <;> simp <;> ring

lemma uLin_apply (c : V 1) (s : ℝ) (v : ℂ) : uLin c s v = Uc c ![s * v.re, s * v.im, 0, 0] := by
  simp only [uLin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, UcL_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  congr 1; ext k; fin_cases k <;> simp <;> ring

lemma uDisk_eq (c : V 1) (s : ℝ) (ζ : ℂ) :
    uDisk c s ζ = uLin c s ζ + Uc c ![0, 0, Real.sqrt (1 - s ^ 2), 0] := by
  rw [uDisk_apply, uLin_apply, ← UcL_apply, ← UcL_apply, ← UcL_apply, ← map_add]
  congr 1; ext k; fin_cases k <;> simp

lemma hasFDerivAt_uDisk (c : V 1) (s : ℝ) (ζ : ℂ) : HasFDerivAt (uDisk c s) (uLin c s) ζ := by
  have : uDisk c s = fun ζ => uLin c s ζ + Uc c ![0, 0, Real.sqrt (1 - s ^ 2), 0] :=
    funext (uDisk_eq c s)
  rw [this]
  exact (uLin c s).hasFDerivAt.add_const _

lemma uDisk_contDiff (c : V 1) (s : ℝ) : ContDiff ℝ ∞ (uDisk c s) := by
  have : uDisk c s = fun ζ => uLin c s ζ + Uc c ![0, 0, Real.sqrt (1 - s ^ 2), 0] :=
    funext (uDisk_eq c s)
  rw [this]
  exact (uLin c s).contDiff.add contDiff_const

lemma roundH_uDisk {c : V 1} (hc : roundH c = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ζ : ℂ) :
    roundH (uDisk c s ζ) = s ^ 2 * ‖ζ‖ ^ 2 + (1 - s ^ 2) := by
  rw [uDisk_apply, roundH_Uc hc, roundH_eq]
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  simp
  rw [Real.sq_sqrt h1, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma uDisk_ne_zero {c : V 1} (hc : roundH c = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ζ : ℂ) :
    uDisk c s ζ ≠ 0 := by
  intro h
  have := roundH_uDisk hc hs0 hs1 ζ
  rw [h, roundH_eq] at this
  simp at this
  nlinarith [sq_nonneg ‖ζ‖, sq_nonneg s]

lemma scaleToS_eq_one {y : V 1} (hy : roundH y = 1) : scaleToS roundH y = 1 := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h, roundH_eq] at hy; simp at hy
  obtain ⟨hr, hx⟩ := scaleToS_round hy0
  exact (Bridge.roundH_starShaped.2.1 y hy0).unique ⟨hr, hx⟩ ⟨one_pos, by simpa using hy⟩

lemma uLin_injective {c : V 1} (hc : roundH c = 1) {s : ℝ} (hs0 : 0 < s) :
    Function.Injective (uLin c s) := by
  intro v w h
  rw [uLin_apply, uLin_apply] at h
  have h' := congrArg (Ucinv c) h
  rw [Ucinv_Uc hc, Ucinv_Uc hc] at h'
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp at h0 h1
  apply Complex.ext
  · rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 hs0.ne'
  · rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 hs0.ne'

lemma dbar_uDisk {c : V 1} (hc : roundH c = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ζ : ℂ) :
    JHolomorphic.dbarJ (Jtilde roundH roundJ) (uDisk c s) ζ = 0 := by
  unfold JHolomorphic.dbarJ
  rw [jtilde_round (uDisk_ne_zero hc hs0 hs1 ζ), roundJ_apply, (hasFDerivAt_uDisk c s ζ).fderiv,
    uLin_apply, uLin_apply, ← Uc_j0, ← UcL_apply, ← UcL_apply, ← map_add]
  have h0 : (![s * (1 : ℂ).re, s * (1 : ℂ).im, 0, 0] : V 1) +
      j0 (n := 1) (![s * Complex.I.re, s * Complex.I.im, 0, 0] : V 1) = 0 := by
    rw [j0_apply_one]; ext k; fin_cases k <;> simp
  rw [h0]; simp

/-- **The flat disk is an embedded holomorphic disk.** -/
theorem isEmbeddedHoloDisk_uDisk {c : V 1} (hc : roundH c = 1) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (e' : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (γ : ℝ → ℂ) (hγW : ∀ t, γ t ∈ W)
    (hγe : ∀ t, e' (γ t) = Uc c (gm (ccwLoop s t) 0))
    (hwind : HasLoopWind (fun t => γ t - z₀) 1) :
    IsEmbeddedHoloDisk roundH roundJ e' z₀ W (uDisk c s) := by
  have hu : ContDiffOn ℝ ∞ (uDisk c s) (closedBall 0 1 \ ((∅ : Finset ℂ) : Set ℂ)) :=
    (uDisk_contDiff c s).contDiffOn
  have hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ ((∅ : Finset ℂ) : Set ℂ), uDisk c s z ≠ 0 :=
    fun z _ => uDisk_ne_zero hc hs0 hs1 z
  have hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ)
      (ball 0 1 \ ((∅ : Finset ℂ) : Set ℂ)) (uDisk c s) :=
    fun z _ => ⟨(hasFDerivAt_uDisk c s z).differentiableAt, dbar_uDisk hc hs0 hs1 z⟩
  have hbd : ∀ z ∈ sphere (0 : ℂ) 1, aCoord roundH (uDisk c s z) = 0 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have : roundH (uDisk c s z) = 1 := by rw [roundH_uDisk hc hs0 hs1, hz1]; ring
    simp [aCoord, scaleToS_eq_one this]
  have hE := energy_le_loopAction_of_aCoord_eq_zero roundH Bridge.roundH_starShaped roundJ
    roundJ_compatible ∅ (by simp) (uDisk c s) hu hu0 hhol hbd (by simp)
  refine ⟨⟨by simp, hu, hu0, hhol, lt_of_le_of_lt hE ENNReal.ofReal_lt_top, γ,
    fun t => ⟨hγW t, ?_⟩, hwind⟩, ?_, ?_⟩
  · rw [hγe t, uDisk_apply]
    congr 1
    have hn : ‖ccwLoop s t‖ = s := by
      have h1 : ‖Complex.exp (2 * ↑π * ↑t * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      simp [ccwLoop, abs_of_pos hs0, h1]
    ext k; fin_cases k
    · simp [gm, ccwLoop]
    · simp [gm, ccwLoop]
    · simp [gm, hn]
    · simp [gm]
  · intro v _ w _ h
    rw [uDisk_eq, uDisk_eq] at h
    exact uLin_injective hc hs0 (add_right_cancel h)
  · intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := hz.1
    have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
    rw [fderivWithin_eq_fderiv (hU z hz') (hasFDerivAt_uDisk c s z).differentiableAt,
      (hasFDerivAt_uDisk c s z).fderiv]
    exact uLin_injective hc hs0

end

end FiniteEnergyPlane

-- ===== HD15 =====

/-!
# Holomorphic disks in the round sphere, part 15: auxiliary estimates for the assembly
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

/-- A `C²` function with a critical zero is quadratically small. -/
lemma exists_quadratic_bound {f : ℂ → ℝ} {z₀ : ℂ} (hf : ContDiffAt ℝ 2 f z₀) (hf0 : f z₀ = 0)
    (hd : fderiv ℝ f z₀ = 0) :
    ∃ C ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ z, dist z z₀ < ρ → |f z| ≤ C * ‖z - z₀‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z₀ := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have hev : ∀ᶠ y in 𝓝 z₀, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hev)
  refine ⟨K, K.2, ρ, hρ, fun z hz => ?_⟩
  have hs : ‖z - z₀‖ < ρ := by rw [← dist_eq_norm]; exact hz
  have hsub : closedBall z₀ ‖z - z₀‖ ⊆ ball z₀ ρ := closedBall_subset_ball hs
  have hdiff : ∀ y ∈ closedBall z₀ ‖z - z₀‖, DifferentiableAt ℝ f y := by
    intro y hy
    have h2 : ContDiffAt ℝ 2 f y := (hball (hsub hy)).2
    exact h2.differentiableAt (by norm_num)
  have hbound : ∀ y ∈ closedBall z₀ ‖z - z₀‖, ‖fderiv ℝ f y‖ ≤ K * ‖z - z₀‖ := by
    intro y hy
    have h := hK.dist_le_mul y (hball (hsub hy)).1 z₀ (hball (mem_ball_self hρ)).1
    rw [hd, dist_zero_right] at h
    refine le_trans h ?_
    gcongr
    exact mem_closedBall.1 hy
  have hmv := (convex_closedBall z₀ ‖z - z₀‖).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  rw [hf0, sub_zero, Real.norm_eq_abs] at hmv
  calc |f z| ≤ K * ‖z - z₀‖ * ‖z - z₀‖ := hmv
    _ = K * ‖z - z₀‖ ^ 2 := by ring

/-- Disjoint compact pieces of an injective continuous image are uniformly separated. -/
lemma exists_sep {e : ℂ → V 1} (he : Continuous e) {K₁ K₂ S : Set ℂ} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) (hS : Set.InjOn e S) (hK₁ : K₁ ⊆ S) (hK₂ : K₂ ⊆ S)
    (hdisj : Disjoint K₁ K₂) : ∃ d > (0 : ℝ), ∀ x ∈ K₁, ∀ y ∈ K₂, d ≤ ‖e x - e y‖ := by
  rcases (K₁ ×ˢ K₂).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx y hy => ?_⟩
    have : (x, y) ∈ K₁ ×ˢ K₂ := ⟨hx, hy⟩
    rw [h] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := (h₁.prod h₂).exists_isMinOn h
      (((he.comp continuous_fst).sub (he.comp continuous_snd)).norm.continuousOn)
    refine ⟨‖e p.1 - e p.2‖, ?_, fun x hx y hy => hmin (show (x, y) ∈ K₁ ×ˢ K₂ from ⟨hx, hy⟩)⟩
    apply norm_pos_iff.2
    intro heq
    have := hS (hK₁ hp.1) (hK₂ hp.2) (sub_eq_zero.1 heq)
    exact Set.disjoint_left.1 hdisj hp.1 (this ▸ hp.2)

/-- The little-o bound of a derivative on a ball. -/
lemma exists_ball_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {f' : ℂ →L[ℝ] E} {z₀ : ℂ} (hf : HasFDerivAt f f' z₀) (hf0 : f z₀ = 0)
    {c : ℝ} (hc : 0 < c) : ∃ ρ > (0 : ℝ), ∀ z, dist z z₀ < ρ → ‖f z - f' (z - z₀)‖ ≤ c * ‖z - z₀‖ := by
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf).def hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have := hball (show z - z₀ ∈ ball (0 : ℂ) ρ by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact hz)
  simp only [Set.mem_ofPred_eq, add_sub_cancel, hf0, sub_zero] at this
  exact this

lemma injective_of_det_ne_zero (L : ℂ →L[ℝ] ℂ) (h : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    Function.Injective L := by
  have := (toCLE L h).injective
  rwa [← toCLE_coe L h]

lemma tr2_two_smul (L : ℂ →L[ℝ] ℂ) : tr2 ((2 : ℝ) • L) = 2 * tr2 L := by
  unfold tr2; simp; ring

lemma det2_two_smul (L : ℂ →L[ℝ] ℂ) : det2 ((2 : ℝ) • L) = 4 * det2 L := by
  unfold det2 cross; simp; ring

end

end FiniteEnergyPlane

-- ===== HD16 =====

/-!
# Holomorphic disks in the round sphere, part 16: the conclusion from the chosen parameters
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma norm_ccwLoop {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : ‖ccwLoop s t‖ = s := by
  have h1 : ‖Complex.exp (2 * ↑π * ↑t * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  simp [ccwLoop, abs_of_nonneg hs, h1]

/-- **The conclusion of Theorem 36 from the chosen parameters.** -/
theorem round36_of_params {e : ℂ → V 1} {ρ r : ℝ} {z₀ : ℂ} {U : Set ℂ} {ε : ℝ}
    (hsm : ContDiff ℝ ∞ e) (hmaps : MapsTo e (ball 0 ρ) (energySurface roundH))
    (hinj : InjOn e (ball 0 ρ)) (himm : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z))
    (hr : 1 < r) (hrρ : r < ρ) (hε : 0 < ε)
    {μ η CΘ M ρ₁ κ δ₀ δ d₀ : ℝ} {L₀ : ℂ →L[ℝ] ℂ} (E : Est e z₀ ρ₁ κ δ₀ μ η CΘ M L₀)
    (hμ : 0 < μ) (hμA : μ = LinearMap.det (fderiv ℝ (chA (e z₀) e) z₀ : ℂ →ₗ[ℝ] ℂ))
    (hd1 : 0 < det2 ((2 : ℝ) • L₀)) (ht1 : 0 < tr2 ((2 : ℝ) • L₀))
    (hηq : 2 * lyM ((2 : ℝ) • L₀) * η ≤ Est.rate μ L₀ / 2)
    (hδ : 0 < δ) (hδρ : 2 * δ ≤ det2 ((2 : ℝ) • L₀) * ρ₁ ^ 2)
    (hBU : ∀ z, dist z z₀ < ρ₁ → z ∈ ball (0 : ℂ) r ∧ z ∈ U)
    (hAinj : InjOn (chA (e z₀) e) (ball z₀ ρ₁))
    (hAdet : ∀ z, dist z z₀ < ρ₁ → 0 < LinearMap.det (fderiv ℝ (chA (e z₀) e) z : ℂ →ₗ[ℝ] ℂ))
    (hKW : ∀ z, dist z z₀ ≤ κ → lyQ ((2 : ℝ) • L₀) (z - z₀) < δ)
    (hclose : ∀ x, dist x z₀ < κ →
      ‖eNew e z₀ ρ₁ κ δ₀ x - e x‖ < d₀ ∧ ‖eNew e z₀ ρ₁ κ δ₀ x - e x‖ ≤ ε)
    (hsep : ∀ x ∈ closedBall z₀ (ρ₁ / 2), ∀ y ∈ closedBall (0 : ℂ) r \ ball z₀ ρ₁,
      d₀ ≤ ‖e x - e y‖)
    (hκρ : κ ≤ ρ₁ / 2)
    (hdisk : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ γ : ℝ → ℂ, (∀ t, dist (γ t) z₀ ≤ κ) ∧
      (∀ t, eNew e z₀ ρ₁ κ δ₀ (γ t) = Uc (e z₀) (gm (ccwLoop s t) 0)) ∧
      HasLoopWind (fun t => γ t - z₀) 1) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk roundH e' r ∧
      (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧
      IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W ∧
      ∃ u : ℂ → V 1, IsEmbeddedHoloDisk roundH roundJ e' z₀ W u := by
  have S := E.S
  have hρ₁ : 0 < ρ₁ := lt_trans S.hκ S.hκρ
  have hrρ' : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  set W := {z : ℂ | lyQ ((2 : ℝ) • L₀) (z - z₀) < δ} with hWdef
  have hWsub : ∀ z ∈ W, dist z z₀ < ρ₁ := by
    intro z hz
    have h1 := lyQ_ge ((2 : ℝ) • L₀) hd1 (z - z₀)
    have hz' : lyQ ((2 : ℝ) • L₀) (z - z₀) < δ := hz
    have h3 : 0 < det2 ((2 : ℝ) • L₀) * ρ₁ ^ 2 := by positivity
    have h2 : det2 ((2 : ℝ) • L₀) * ‖z - z₀‖ ^ 2 < det2 ((2 : ℝ) • L₀) * ρ₁ ^ 2 := by linarith
    have h4 : ‖z - z₀‖ ^ 2 < ρ₁ ^ 2 := lt_of_mul_lt_mul_left h2 hd1.le
    rw [dist_eq_norm]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ₁.le two_ne_zero).1 h4
  have hWopen : IsOpen W :=
    isOpen_lt ((lyQ_contDiff _).continuous.comp (continuous_id.sub continuous_const))
      continuous_const
  have hz₀W : z₀ ∈ W := hKW z₀ (by rw [dist_self]; exact S.hκ.le)
  have hnot : ∀ x ∈ ball (0 : ℂ) r, ∀ y ∈ ball (0 : ℂ) r, dist x z₀ < κ → ρ₁ ≤ dist y z₀ →
      eNew e z₀ ρ₁ κ δ₀ x ≠ e y := by
    intro x _ y hy hx hy' heq
    have h1 := hsep x (mem_closedBall.2 (by linarith)) y
      ⟨ball_subset_closedBall hy, fun h => absurd (mem_ball.1 h) (not_lt.2 hy')⟩
    have h2 := (hclose x hx).1
    rw [heq, norm_sub_rev] at h2
    linarith
  have hNE := E.nicelyElliptic hμ hμA
  refine ⟨W, hWopen.mem_nhds hz₀W, fun z hz => (hBU z (hWsub z hz)).2, eNew e z₀ ρ₁ κ δ₀,
    ⟨S.eNew_contDiff, hr, ?_, ?_, ?_⟩, ?_, S.eNew_z₀, ?_, fun z hz =>
      E.charField_eNew_eq_zero_iff hμ hd1 ht1 hηq (hWsub z hz),
    hNE.1, by rw [hNE.2]; exact hμ, E.leavesIssueFrom hμ hd1 ht1 hηq hδ hδρ, ?_⟩
  · -- maps to the sphere
    intro z hz
    show roundH _ = 1
    by_cases h : dist z z₀ < ρ₁
    · exact S.roundH_eNew h
    · rw [S.eNew_of_far (by linarith [not_lt.1 h, S.hκρ])]; exact hmaps (hrρ' hz)
  · -- injective
    intro x hx y hy hxy
    by_cases hxρ : dist x z₀ < ρ₁
    · by_cases hyρ : dist y z₀ < ρ₁
      · have h := congrArg (coordA (e z₀)) hxy
        rw [S.coordA_eNew hxρ, S.coordA_eNew hyρ] at h
        exact hAinj (mem_ball.2 hxρ) (mem_ball.2 hyρ) h
      · rw [S.eNew_of_far (z := y) (by linarith [not_lt.1 hyρ, S.hκρ])] at hxy
        by_cases hxκ : dist x z₀ < κ
        · exact absurd hxy (hnot x hx y hy hxκ (not_lt.1 hyρ))
        · rw [S.eNew_of_far (not_lt.1 hxκ)] at hxy
          exact hinj (hrρ' hx) (hrρ' hy) hxy
    · rw [S.eNew_of_far (z := x) (by linarith [not_lt.1 hxρ, S.hκρ])] at hxy
      by_cases hyκ : dist y z₀ < κ
      · exact absurd hxy.symm (hnot y hy x hx hyκ (not_lt.1 hxρ))
      · rw [S.eNew_of_far (not_lt.1 hyκ)] at hxy
        exact hinj (hrρ' hx) (hrρ' hy) hxy
  · -- immersion
    intro z hz
    by_cases h : dist z z₀ < ρ₁
    · have hev : (fun w => coordA (e z₀) (eNew e z₀ ρ₁ κ δ₀ w)) =ᶠ[𝓝 z] chA (e z₀) e := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 h)] with w hw
        exact S.coordA_eNew (mem_ball.1 hw)
      have hd1' : DifferentiableAt ℝ (eNew e z₀ ρ₁ κ δ₀) z :=
        S.eNew_contDiff.differentiable (by simp) z
      have hd2 : DifferentiableAt ℝ (coordA (e z₀)) (eNew e z₀ ρ₁ κ δ₀ z) :=
        (coordA_contDiff _).differentiable (by simp) _
      have hch : fderiv ℝ (chA (e z₀) e) z =
          (fderiv ℝ (coordA (e z₀)) (eNew e z₀ ρ₁ κ δ₀ z)).comp
            (fderiv ℝ (eNew e z₀ ρ₁ κ δ₀) z) := by
        rw [← hev.fderiv_eq]
        exact fderiv_comp z hd2 hd1'
      intro v w hvw
      have hA := injective_of_det_ne_zero _ (hAdet z h).ne'
      apply hA
      rw [hch, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
    · rw [(S.eNew_eventuallyEq_far (by linarith [not_lt.1 h, S.hκρ])).fderiv_eq]
      exact himm z (hrρ' hz)
  · -- equal to `e` off `W`
    intro z hz
    apply S.eNew_eventuallyEq_far
    by_contra h
    exact hz (hKW z (not_lt.1 h))
  · -- close to `e`
    intro z
    by_cases h : dist z z₀ < κ
    · exact (hclose z h).2
    · rw [S.eNew_of_far (not_lt.1 h), sub_self, norm_zero]; exact hε.le
  · -- the holomorphic disk
    obtain ⟨s, hs0, hs1, γ, hγκ, hγe, hwind⟩ := hdisk
    exact ⟨uDisk (e z₀) s, isEmbeddedHoloDisk_uDisk S.hc hs0 hs1 _ z₀ W γ
      (fun t => hKW _ (hγκ t)) hγe hwind⟩

end

end FiniteEnergyPlane

-- ===== HD17 =====

/-!
# Holomorphic disks in the round sphere, part 17: Hofer's Theorem 36 for the round sphere
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

lemma eta_bound {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) : 2 * q * (c / (4 * q + 4)) ≤ c / 2 := by
  have h1 : 0 < 4 * q + 4 := by linarith
  rw [show 2 * q * (c / (4 * q + 4)) = c * (2 * q) / (4 * q + 4) by ring, div_le_div_iff₀ h1
    (by norm_num)]
  nlinarith

lemma sq_le_of_le_one {κ m : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hm : κ ≤ m) : κ ^ 2 ≤ m := by
  calc κ ^ 2 = κ * κ := sq κ
    _ ≤ 1 * m := mul_le_mul h1 hm h0 zero_le_one
    _ = m := one_mul m

lemma mul_lt_of_le_div {C x m d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hx : x ≤ m)
    (hm : m ≤ d / (2 * (C + 1))) : C * x < d := by
  have h1 : 0 < 2 * (C + 1) := by linarith
  have h2 : C * x ≤ C * (d / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (le_trans hx hm) hC
  have h3 : C * (d / (2 * (C + 1))) < d := by
    rw [mul_div_assoc', div_lt_iff₀ h1]; nlinarith
  linarith

lemma mul_le_of_le_div {C x m d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hx : x ≤ m)
    (hm : m ≤ d / (C + 1)) : C * x ≤ d := by
  have h1 : 0 < C + 1 := by linarith
  have h2 : C * x ≤ C * (d / (C + 1)) := mul_le_mul_of_nonneg_left (le_trans hx hm) hC
  have h3 : C * (d / (C + 1)) ≤ d := by
    rw [mul_div_assoc', div_le_iff₀ h1]; nlinarith
  linarith

lemma lam_eq {κ X : ℝ} (hκ : 0 < κ) : lam κ (κ ^ 2 / 2 * Real.exp (-X)) = X := by
  unfold lam
  rw [show 2 * (κ ^ 2 / 2 * Real.exp (-X)) = κ ^ 2 * Real.exp (-X) by ring,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma lam_bound {M C η : ℝ} (hη : 0 < η) : 2 * M * C ≤ η / 2 * (4 * M * C / η + 1) := by
  have : η / 2 * (4 * M * C / η + 1) = 2 * M * C + η / 2 := by field_simp; ring
  rw [this]; linarith

/-- **Hofer (1993), Theorem 36, for the round sphere.** -/
theorem round36 (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk roundH e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : 0 < charTrace e z₀) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk roundH e' r ∧
      (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧
      IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W ∧
      ∃ u : ℂ → V 1, IsEmbeddedHoloDisk roundH roundJ e' z₀ W u := by
  obtain ⟨hsm, -, hmaps, hinj, himm⟩ := he
  have hrρ' : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  have hz₀ρ : z₀ ∈ ball (0 : ℂ) ρ := hrρ' hz₀
  have hc : roundH (e z₀) = 1 := hmaps hz₀ρ
  have hS : ∀ᶠ z in 𝓝 z₀, roundH (e z) = 1 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz₀ρ) fun z hz => hmaps hz
  have hA0 : chA (e z₀) e z₀ = 0 := chA_self hc
  have hAsm : ContDiff ℝ ∞ (chA (e z₀) e) := chA_contDiff _ hsm
  have hA2 : ContDiffAt ℝ 2 (chA (e z₀) e) z₀ := (hAsm.of_le (by norm_cast)).contDiffAt
  have hΘsm : ContDiffAt ℝ ∞ (chT (e z₀) e) z₀ :=
    chT_contDiffAt _ hsm (by rw [coordW_self hc]; exact Complex.one_mem_slitPlane)
  have hΘ2 : ContDiffAt ℝ 2 (chT (e z₀) e) z₀ := hΘsm.of_le (by norm_cast)
  have hcf := charField_eventually_eq hsm hc hS
  obtain ⟨L₀, hL₀, hre, him⟩ := hasFDerivAt_cfE hA2 hΘ2 hA0
  have hfd : fderiv ℝ (charField e) z₀ = L₀ := by rw [hcf.fderiv_eq, hL₀.fderiv]
  obtain ⟨μ, hμA⟩ : ∃ μ, μ = LinearMap.det (fderiv ℝ (chA (e z₀) e) z₀ : ℂ →ₗ[ℝ] ℂ) :=
    ⟨_, rfl⟩
  have htrL : LinearMap.trace ℝ ℂ (L₀ : ℂ →ₗ[ℝ] ℂ) = μ := by
    rw [hμA]; exact trace_of_hasFDerivAt_cfE hΘ2 hre him
  have hμ : 0 < μ := by
    rw [← htrL, ← hfd]; exact htr
  have ht1 : 0 < tr2 ((2 : ℝ) • L₀) := by
    rw [tr2_two_smul, tr2_eq, ← hfd]
    have := htr; unfold charTrace at this; linarith
  have hd1 : 0 < det2 ((2 : ℝ) • L₀) := by
    rw [det2_two_smul, det2_eq, ← hfd]
    have := hdet; unfold charDet at this; linarith
  -- `Θ` is critical and quadratically small
  have hcfz : cfE (chA (e z₀) e) (chT (e z₀) e) z₀ = 0 := by rw [← hcf.eq_of_nhds]; exact h₀
  have hDΘ := fderiv_eq_zero_of_cfE hA0 hcfz
  obtain ⟨CΘ, hCΘ, ρΘ, hρΘ, hΘb⟩ := exists_quadratic_bound hΘ2 (chT_self hc) hDΘ
  -- the constants
  have hc₀ : 0 < Est.rate μ L₀ := lt_min (mul_pos hμ hd1) (mul_pos hd1 ht1)
  have hq := lyM_nonneg ((2 : ℝ) • L₀)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = Est.rate μ L₀ / (4 * lyM ((2 : ℝ) • L₀) + 4) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact div_pos hc₀ (by linarith)
  have hηq : 2 * lyM ((2 : ℝ) • L₀) * η ≤ Est.rate μ L₀ / 2 := by
    rw [hηdef]; exact eta_bound hq hc₀
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  -- the little-o estimates
  have hD0 := hasFDerivAt_cfE_zero hA2 hA0
  rw [← hμA] at hD0
  have hcf0 : cfE (chA (e z₀) e) (fun _ => 0) z₀ = 0 := by
    apply Complex.ext <;> simp [cfE, hA0, cross]
  obtain ⟨ρ0, hρ0, hE0⟩ := exists_ball_of_hasFDerivAt hD0 hcf0 (half_pos hη)
  obtain ⟨ρ1', hρ1', hE1⟩ := exists_ball_of_hasFDerivAt hL₀ hcfz (half_pos hη)
  -- the inverse chart
  obtain ⟨ρA, hρA, hAinj, hAdet, ρB, hρB, φ, hφc, hφ0, hφinj, hφdet, hφA⟩ :=
    exists_inverse_chart hAsm hA0 (hμA ▸ hμ)
  -- the radius `ρ₁`
  have hN : ((ball (0 : ℂ) r ∩ U) ∩ {z | roundH (e z) = 1 ∧ 0 < (coordW (e z₀) (e z)).re ∧
      ‖chA (e z₀) e z‖ < 1}) ∩ ball z₀ (min (min ρΘ ρ0) (min ρ1' ρA)) ∈ 𝓝 z₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (isOpen_ball.mem_nhds hz₀) hU)
      (eventually_good hsm hc hS)) (ball_mem_nhds _ (by positivity))
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hB : ∀ z, dist z z₀ < ρ₁ → z ∈ ball (0 : ℂ) r ∧ z ∈ U ∧
      (roundH (e z) = 1 ∧ 0 < (coordW (e z₀) (e z)).re ∧ ‖chA (e z₀) e z‖ < 1) ∧
      dist z z₀ < ρΘ ∧ dist z z₀ < ρ0 ∧ dist z z₀ < ρ1' ∧ dist z z₀ < ρA := by
    intro z hz
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hball (mem_ball.2 hz)
    have h4' := mem_ball.1 h4
    have m1 := min_le_left (min ρΘ ρ0) (min ρ1' ρA)
    have m2 := min_le_right (min ρΘ ρ0) (min ρ1' ρA)
    have m3 := min_le_left ρΘ ρ0
    have m4 := min_le_right ρΘ ρ0
    have m5 := min_le_left ρ1' ρA
    have m6 := min_le_right ρ1' ρA
    exact ⟨h1, h2, h3, by linarith, by linarith, by linarith, by linarith⟩
  -- separation
  have hK₁ : closedBall z₀ (ρ₁ / 2) ⊆ ball (0 : ℂ) ρ := fun x hx =>
    hrρ' (hB x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).1
  have hK₂ : closedBall (0 : ℂ) r \ ball z₀ ρ₁ ⊆ ball (0 : ℂ) ρ := fun x hx =>
    closedBall_subset_ball hrρ hx.1
  obtain ⟨d₀, hd₀, hsep⟩ := exists_sep hsm.continuous (isCompact_closedBall z₀ (ρ₁ / 2))
    ((isCompact_closedBall _ _).diff isOpen_ball) hinj hK₁ hK₂
    (Set.disjoint_left.2 fun x hx hx2 => hx2.2 (mem_ball.2
      (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))))
  -- `δ`, `κ`, `δ₀`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = det2 ((2 : ℝ) • L₀) * ρ₁ ^ 2 / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδρ : 2 * δ ≤ det2 ((2 : ℝ) • L₀) * ρ₁ ^ 2 := by rw [hδdef]; linarith
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = min (δ / (2 * (lyM ((2 : ℝ) • L₀) + 1)))
      (min (d₀ / (2 * (CΘ + 1))) (ε / (CΘ + 1))) := ⟨_, rfl⟩
  have hm₁pos : 0 < m₁ := by rw [hm₁]; positivity
  have hm₁a : m₁ ≤ δ / (2 * (lyM ((2 : ℝ) • L₀) + 1)) := by rw [hm₁]; exact min_le_left _ _
  have hm₁b : m₁ ≤ d₀ / (2 * (CΘ + 1)) := by
    rw [hm₁]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hm₁c : m₁ ≤ ε / (CΘ + 1) := by
    rw [hm₁]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (ρ₁ / 2) (min 1 m₁) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hκρ : κ ≤ ρ₁ / 2 := by rw [hκdef]; exact min_le_left _ _
  have hκ1 : κ ≤ 1 := by rw [hκdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hκm : κ ≤ m₁ := by rw [hκdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hκ2 : κ ^ 2 ≤ m₁ := sq_le_of_le_one hκ.le hκ1 hκm
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 4 * M * CΘ / η + 1 := ⟨_, rfl⟩
  have hX : 0 < X := by rw [hXdef]; positivity
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = κ ^ 2 / 2 * Real.exp (-X) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := by rw [hδ₀def]; positivity
  have hexp : Real.exp (-X) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hκδ : 2 * δ₀ < κ ^ 2 := by
    rw [hδ₀def, show 2 * (κ ^ 2 / 2 * Real.exp (-X)) = κ ^ 2 * Real.exp (-X) by ring]
    exact mul_lt_of_lt_one_right (by positivity) hexp
  have hlam : 2 * M * CΘ ≤ η / 2 * lam κ δ₀ := by
    rw [hδ₀def, lam_eq hκ, hXdef]; exact lam_bound hη
  -- the setup
  have S : Setup e z₀ ρ₁ κ δ₀ := ⟨hsm, hc, fun z hz => (hB z hz).2.2.1, hδ₀, hκδ, hκ,
    by linarith⟩
  have E : Est e z₀ ρ₁ κ δ₀ μ η CΘ M L₀ := by
    refine ⟨S, fun z hz => hΘb z (hB z hz).2.2.2.1, fun z hz => ?_, fun z hz => ?_, hM, hM0,
      hCΘ, hlam⟩
    · have h := hE0 z (hB z hz).2.2.2.2.1
      simpa using h
    · exact hE1 z (hB z hz).2.2.2.2.2.1
  have hKW : ∀ z, dist z z₀ ≤ κ → lyQ ((2 : ℝ) • L₀) (z - z₀) < δ := by
    intro z hz
    have h1 := lyQ_le ((2 : ℝ) • L₀) (z - z₀)
    rw [dist_eq_norm] at hz
    have h2 : ‖z - z₀‖ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h3 := mul_lt_of_le_div hq hδ (le_trans h2 hκ2) hm₁a
    linarith
  have hclose : ∀ x, dist x z₀ < κ → ‖eNew e z₀ ρ₁ κ δ₀ x - e x‖ < d₀ ∧
      ‖eNew e z₀ ρ₁ κ δ₀ x - e x‖ ≤ ε := by
    intro x hx
    have hx1 : dist x z₀ < ρ₁ := by linarith
    have h1 := S.norm_eNew_sub hx1
    have h2 := hΘb x (hB x hx1).2.2.2.1
    have h3 : ‖x - z₀‖ ^ 2 ≤ κ ^ 2 := by
      rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg hx.le 2
    have h4 := mul_lt_of_le_div hCΘ hd₀ (le_trans h3 hκ2) hm₁b
    have h5 := mul_le_of_le_div hCΘ hε (le_trans h3 hκ2) hm₁c
    exact ⟨by linarith, by linarith⟩
  -- the boundary loop of the holomorphic disk
  have hdisk : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ γ : ℝ → ℂ, (∀ t, dist (γ t) z₀ ≤ κ) ∧
      (∀ t, eNew e z₀ ρ₁ κ δ₀ (γ t) = Uc (e z₀) (gm (ccwLoop s t) 0)) ∧
      HasLoopWind (fun t => γ t - z₀) 1 := by
    have hφcont : ContinuousAt φ 0 := hφc.continuous.continuousAt
    obtain ⟨s₁, hs₁, hφs⟩ := Metric.continuousAt_iff.1 hφcont (Real.sqrt δ₀)
      (Real.sqrt_pos.2 hδ₀)
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min s₁ (min ρB 1) / 2 := ⟨_, rfl⟩
    have hmin1 := min_le_left s₁ (min ρB 1)
    have hmin2 := le_trans (min_le_right s₁ (min ρB 1)) (min_le_left ρB 1)
    have hmin3 := le_trans (min_le_right s₁ (min ρB 1)) (min_le_right ρB 1)
    have hminpos : 0 < min s₁ (min ρB 1) := by positivity
    have hs0 : 0 < s := by rw [hsdef]; positivity
    have hss₁ : s < s₁ := by rw [hsdef]; linarith
    have hsB : s < ρB := by rw [hsdef]; linarith
    have hs1 : s < 1 := by rw [hsdef]; linarith
    have hsqrt : Real.sqrt δ₀ < κ := by
      rw [Real.sqrt_lt' hκ]; linarith
    have hγ : ∀ t, ccwLoop s t ∈ ball (0 : ℂ) ρB ∧ dist (φ (ccwLoop s t)) z₀ < Real.sqrt δ₀ := by
      intro t
      have hn := norm_ccwLoop hs0.le t
      refine ⟨by rw [mem_ball, dist_zero_right, hn]; exact hsB, ?_⟩
      have := hφs (x := ccwLoop s t) (by rw [dist_zero_right, hn]; exact hss₁)
      rwa [hφ0] at this
    refine ⟨s, hs0, hs1, fun t => φ (ccwLoop s t), fun t => le_of_lt (lt_trans (hγ t).2 hsqrt),
      fun t => ?_, ?_⟩
    · have h1 : dist (φ (ccwLoop s t)) z₀ < ρ₁ := by linarith [(hγ t).2]
      rw [S.eNew_of_lt h1]
      unfold gG
      rw [(hφA _ (hγ t).1).1]
      have h2 : ‖φ (ccwLoop s t) - z₀‖ ^ 2 ≤ δ₀ := by
        have := (hγ t).2
        rw [dist_eq_norm] at this
        have h0 : 0 ≤ ‖φ (ccwLoop s t) - z₀‖ := norm_nonneg _
        have := pow_le_pow_left₀ h0 this.le 2
        rwa [Real.sq_sqrt hδ₀.le] at this
      rw [S.Tflat_eq_zero_near h2]
    · have := hasLoopWind_comp_ccwLoop_sub_of_injOn φ ρB hφc hφinj hφdet s hs0 hsB
      rwa [hφ0] at this
  exact round36_of_params hsm hmaps hinj himm hr hrρ hε E hμ hμA hd1 ht1 hηq hδ hδρ
    (fun z hz => ⟨(hB z hz).1, (hB z hz).2.1⟩)
    (fun x hx y hy hxy => hAinj (mem_ball.2 (hB x (mem_ball.1 hx)).2.2.2.2.2.2)
      (mem_ball.2 (hB y (mem_ball.1 hy)).2.2.2.2.2.2) hxy)
    (fun z hz => hAdet z (mem_ball.2 (hB z hz).2.2.2.2.2.2)) hKW hclose hsep hκρ hdisk

end

end FiniteEnergyPlane


open FiniteEnergyPlane MeasureTheory Metric Filter Topology in
open scoped ContDiff ENNReal NNReal Real in
theorem solution (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk roundH e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : 0 < charTrace e z₀) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk roundH e' r ∧ (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧ IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W ∧
      ∃ u : ℂ → V 1, IsEmbeddedHoloDisk roundH roundJ e' z₀ W u :=
  FiniteEnergyPlane.round36 e ρ he r hr hrρ z₀ hz₀ h₀ hdet htr U hU ε hε
