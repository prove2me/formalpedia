-- Prove2me | solution 1 for AtlasLightBending.ray_first_variation
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-11-29T17:14:56.533664+00:00
-- url     : https://prove2.me/submissions/5f41bc08-bf30-479c-b23a-7d6d4f184dc5

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc

section
open Filter Topology
open scoped ContDiff

namespace ExactVacuumAtlas

variable {n : ℕ}

theorem pd_eq_of_hasDerivAt {f : Pt n → ℝ} {x : Pt n} {i : Fin n} {d : ℝ}
    (h : HasDerivAt (fun u : ℝ => f (Function.update x i u)) d (x i)) : pd i f x = d :=
  h.deriv

theorem pd_const (c : ℝ) (i : Fin n) (x : Pt n) : pd i (fun _ => c) x = 0 := by
  simp [pd]

/-- Near `u = xᵢ`, the slice `u ↦ x with xᵢ := u` stays inside an open set containing `x`. -/
theorem eventually_update_mem {V : Set (Pt n)} (hV : IsOpen V) {x : Pt n} (hx : x ∈ V)
    (i : Fin n) : ∀ᶠ u in 𝓝 (x i), Function.update x i u ∈ V := by
  have hc : Continuous fun u : ℝ => Function.update x i u :=
    continuous_const.update i continuous_id
  have hmem : V ∈ 𝓝 (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hV.mem_nhds hx
  exact hc.continuousAt.preimage_mem_nhds hmem

/-- `pd` is local: functions that agree on an open set have the same `pd` there. -/
theorem pd_congr_of_eqOn {f h : Pt n → ℝ} {V : Set (Pt n)} (hV : IsOpen V) {x : Pt n}
    (hx : x ∈ V) (hfh : Set.EqOn f h V) (i : Fin n) : pd i f x = pd i h x := by
  unfold pd
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eventually_update_mem hV hx i] with u hu
  exact hfh hu

end ExactVacuumAtlas
end

section
open scoped ContDiff

namespace ExactVacuumAtlas

variable {n : ℕ}

namespace SmoothOn

variable {U V : Set (Pt n)} {A B : Pt n → Matrix (Fin n) (Fin n) ℝ}

end SmoothOn

section rules

variable {U : Set (Pt n)} (hU : IsOpen U) {y : Pt n} (hy : y ∈ U) (i : Fin n)
  {A B : Pt n → Matrix (Fin n) (Fin n) ℝ}
include hU hy

end rules

theorem det_ne_zero_of_mul_eq_one {J K : Matrix (Fin n) (Fin n) ℝ} (h : J * K = 1) : J.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- A right inverse is `det⁻¹ • adjugate` (Cramer). -/
theorem eq_inv_smul_adjugate {J K : Matrix (Fin n) (Fin n) ℝ} (h : J * K = 1) :
    K = (J.det)⁻¹ • J.adjugate := by
  have hd : J.det ≠ 0 := det_ne_zero_of_mul_eq_one h
  have hKJ : K * J = 1 := mul_eq_one_comm.mp h
  have e : J.det • K = J.adjugate := by
    calc J.det • K = K * (J.det • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mul_smul, mul_one]
      _ = K * (J * J.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (K * J) * J.adjugate := by rw [mul_assoc]
      _ = J.adjugate := by rw [hKJ, one_mul]
  rw [← e, smul_smul, inv_mul_cancel₀ hd, one_smul]

end ExactVacuumAtlas
end

section
open Filter Topology
open scoped ContDiff

namespace ExactVacuumAtlas.Variation

variable {n : ℕ}

theorem differentiableAt_joint {φ : ℝ × Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W) {p : ℝ × Pt n} (hp : p ∈ W) : DifferentiableAt ℝ φ p :=
  (hφ.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)

/-- Coordinate slice of a jointly differentiable map. -/
theorem hasDerivAt_slice_joint {φ : ℝ × Pt n → ℝ} {p : ℝ × Pt n} (hd : DifferentiableAt ℝ φ p)
    (i : Fin n) :
    HasDerivAt (fun u : ℝ => φ (p.1, Function.update p.2 i u))
      (fderiv ℝ φ p ((0 : ℝ), (Pi.single i 1 : Pt n))) (p.2 i) := by
  have h1 : HasDerivAt (fun u : ℝ => (p.1, Function.update p.2 i u))
      ((0 : ℝ), (Pi.single i 1 : Pt n)) (p.2 i) :=
    (hasDerivAt_const _ p.1).prodMk (hasDerivAt_update p.2 i (p.2 i))
  have h2 : HasFDerivAt φ (fderiv ℝ φ p) (p.1, Function.update p.2 i (p.2 i)) := by
    rw [Function.update_eq_self]; exact hd.hasFDerivAt
  exact h2.comp_hasDerivAt (p.2 i) h1

/-- Parameter slice of a jointly differentiable map. -/
theorem hasDerivAt_param_joint {φ : ℝ × Pt n → ℝ} {p : ℝ × Pt n} (hd : DifferentiableAt ℝ φ p) :
    HasDerivAt (fun ε : ℝ => φ (ε, p.2)) (fderiv ℝ φ p ((1 : ℝ), (0 : Pt n))) p.1 := by
  have h1 : HasDerivAt (fun ε : ℝ => (ε, p.2)) ((1 : ℝ), (0 : Pt n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasFDerivAt φ (fderiv ℝ φ p) (p.1, p.2) := hd.hasFDerivAt
  exact h2.comp_hasDerivAt p.1 h1

/-- On `W`, `pd i (φ(ε, ·)) y = Dφ(ε, y)(0, eᵢ)`. -/
theorem pd_eq_fderiv_joint {φ : ℝ × Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W) {ε : ℝ} {y : Pt n} (hy : (ε, y) ∈ W) (i : Fin n) :
    pd i (fun z => φ (ε, z)) y = fderiv ℝ φ (ε, y) ((0 : ℝ), (Pi.single i 1 : Pt n)) :=
  pd_eq_of_hasDerivAt (hasDerivAt_slice_joint (p := (ε, y)) (differentiableAt_joint hW hφ hy) i)

theorem contDiffOn_pd_joint_aux {φ : ℝ × Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => pd i (fun z => φ (p.1, z)) p.2) W := by
  have hd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ φ p ((0 : ℝ), (Pi.single i 1 : Pt n))) W :=
    (hφ.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  refine hd.congr fun p hp => ?_
  have hp' : (p.1, p.2) ∈ W := hp
  exact pd_eq_fderiv_joint hW hφ hp' i

/-- Coordinate derivatives of a jointly `C^∞` family are jointly `C^∞`. -/
theorem contDiffOn_pd_joint {Φ : ℝ → Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => Φ p.1 p.2) W) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => pd i (Φ p.1) p.2) W :=
  contDiffOn_pd_joint_aux hW hΦ i

/-- The open parameter slice `{y | (ε₀, y) ∈ W}`. -/
theorem isOpen_slice {W : Set (ℝ × Pt n)} (hW : IsOpen W) (ε₀ : ℝ) :
    IsOpen {y : Pt n | (ε₀, y) ∈ W} :=
  hW.preimage (continuous_const.prodMk continuous_id)

theorem hasDerivAt_param_of_joint_aux {φ : ℝ × Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W) {ε₀ : ℝ} {y : Pt n} (hy : (ε₀, y) ∈ W) :
    HasDerivAt (fun ε => φ (ε, y)) (deriv (fun ε => φ (ε, y)) ε₀) ε₀ :=
  (hasDerivAt_param_joint (p := (ε₀, y)) (differentiableAt_joint hW hφ hy)).differentiableAt.hasDerivAt

/-- A jointly `C^∞` family has a genuine parameter derivative at every point of `W`. -/
theorem hasDerivAt_param_of_joint {Φ : ℝ → Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => Φ p.1 p.2) W) {ε₀ : ℝ} {y : Pt n} (hy : (ε₀, y) ∈ W) :
    HasDerivAt (fun ε => Φ ε y) (deriv (fun ε => Φ ε y) ε₀) ε₀ :=
  hasDerivAt_param_of_joint_aux hW hΦ hy

theorem hasDerivAt_pd_param_aux {φ : ℝ × Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W) {ε₀ : ℝ} {x : Pt n} (hx : (ε₀, x) ∈ W)
    {ψ : Pt n → ℝ} (hψ : ∀ y, (ε₀, y) ∈ W → HasDerivAt (fun ε => φ (ε, y)) (ψ y) ε₀) (i : Fin n) :
    HasDerivAt (fun ε => pd i (fun z => φ (ε, z)) x) (pd i ψ x) ε₀ := by
  have hDs : ContDiffOn ℝ ∞ (fderiv ℝ φ) W := hφ.fderiv_of_isOpen hW (by simp)
  have hDd : DifferentiableAt ℝ (fderiv ℝ φ) (ε₀, x) :=
    (hDs.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  -- near `ε₀` the function is `ε ↦ Dφ(ε, x)(0, eᵢ)`
  have hev : (fun ε => pd i (fun z => φ (ε, z)) x) =ᶠ[𝓝 ε₀]
      fun ε => fderiv ℝ φ (ε, x) ((0 : ℝ), (Pi.single i 1 : Pt n)) := by
    have hc : ContinuousAt (fun ε : ℝ => (ε, x)) ε₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds (hW.mem_nhds hx)] with ε hε
    exact pd_eq_fderiv_joint hW hφ hε i
  have h1 : HasDerivAt (fun ε : ℝ => (ε, x)) ((1 : ℝ), (0 : Pt n)) ε₀ :=
    (hasDerivAt_id ε₀).prodMk (hasDerivAt_const ε₀ x)
  have h2 : HasDerivAt (fun ε => fderiv ℝ φ (ε, x))
      (fderiv ℝ (fderiv ℝ φ) (ε₀, x) ((1 : ℝ), (0 : Pt n))) ε₀ :=
    HasFDerivAt.comp_hasDerivAt (x := ε₀) (hl := hDd.hasFDerivAt) (hf := h1)
  have h3 : HasDerivAt (fun ε => fderiv ℝ φ (ε, x) ((0 : ℝ), (Pi.single i 1 : Pt n)))
      (fderiv ℝ (fderiv ℝ φ) (ε₀, x) ((1 : ℝ), (0 : Pt n)) ((0 : ℝ), (Pi.single i 1 : Pt n))) ε₀ := by
    have := h2.clm_apply (hasDerivAt_const ε₀ ((0 : ℝ), (Pi.single i 1 : Pt n)))
    simpa only [map_zero, add_zero] using this
  -- `ψ = Dφ(ε₀, ·)(1, 0)` on the open slice
  have hψeq : Set.EqOn ψ (fun y => fderiv ℝ φ (ε₀, y) ((1 : ℝ), (0 : Pt n))) {y | (ε₀, y) ∈ W} :=
    fun y hy => (hψ y hy).unique
      (hasDerivAt_param_joint (p := (ε₀, y)) (differentiableAt_joint hW hφ hy))
  have h5 : HasDerivAt (fun u : ℝ => (ε₀, Function.update x i u))
      ((0 : ℝ), (Pi.single i 1 : Pt n)) (x i) :=
    (hasDerivAt_const _ ε₀).prodMk (hasDerivAt_update x i (x i))
  have h6 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (ε₀, x))
      (ε₀, Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hDd.hasFDerivAt
  have h7 : HasDerivAt (fun u : ℝ => fderiv ℝ φ (ε₀, Function.update x i u))
      (fderiv ℝ (fderiv ℝ φ) (ε₀, x) ((0 : ℝ), (Pi.single i 1 : Pt n))) (x i) :=
    HasFDerivAt.comp_hasDerivAt (x := x i) (hl := h6) (hf := h5)
  have h8 : HasDerivAt (fun u : ℝ => fderiv ℝ φ (ε₀, Function.update x i u) ((1 : ℝ), (0 : Pt n)))
      (fderiv ℝ (fderiv ℝ φ) (ε₀, x) ((0 : ℝ), (Pi.single i 1 : Pt n)) ((1 : ℝ), (0 : Pt n))) (x i) := by
    have := h7.clm_apply (hasDerivAt_const (x i) ((1 : ℝ), (0 : Pt n)))
    simpa only [map_zero, add_zero] using this
  have h4 : pd i ψ x = fderiv ℝ (fderiv ℝ φ) (ε₀, x) ((0 : ℝ), (Pi.single i 1 : Pt n))
      ((1 : ℝ), (0 : Pt n)) := by
    rw [pd_congr_of_eqOn (isOpen_slice hW ε₀) hx hψeq i]
    exact pd_eq_of_hasDerivAt h8
  have hsymm : IsSymmSndFDerivAt ℝ φ (ε₀, x) :=
    (hφ.contDiffAt (hW.mem_nhds hx)).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  rw [h4, hsymm]
  exact h3.congr_of_eventuallyEq hev

/-- **Parameter/coordinate interchange.** `Φ` jointly `C^∞` on the open `W ∋ (ε₀, x)`; `ψ y` is the
genuine parameter derivative of `ε ↦ Φ ε y` at `ε₀` on the slice. Then
`d/dε|_{ε₀} pd i (Φ ε) x = pd i ψ x`. -/
theorem hasDerivAt_pd_param {Φ : ℝ → Pt n → ℝ} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => Φ p.1 p.2) W) {ε₀ : ℝ} {x : Pt n} (hx : (ε₀, x) ∈ W)
    {ψ : Pt n → ℝ} (hψ : ∀ y, (ε₀, y) ∈ W → HasDerivAt (fun ε => Φ ε y) (ψ y) ε₀) (i : Fin n) :
    HasDerivAt (fun ε => pd i (Φ ε) x) (pd i ψ x) ε₀ :=
  hasDerivAt_pd_param_aux hW hΦ hx hψ i

section inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_det_of {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun p => A p a b) s) : ContDiffOn ℝ ∞ (fun p => (A p).det) s := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun e _ => hA (σ e) e)

theorem contDiffOn_adjugate_of {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun p => A p a b) s) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun p => (A p).adjugate a b) s := by
  simp only [Matrix.adjugate_apply]
  refine contDiffOn_det_of fun p q => ?_
  by_cases hp : p = b
  · subst hp
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hp]
    exact hA p q

/-- A left inverse of a `C^∞` matrix family is `C^∞` (it is `det⁻¹ • adjugate`). -/
theorem contDiffOn_left_inverse {s : Set E} {A B : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun p => A p a b) s) (hBA : ∀ p ∈ s, B p * A p = 1) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun p => B p a b) s := by
  have hAB : ∀ p ∈ s, A p * B p = 1 := fun p hp => mul_eq_one_comm.mp (hBA p hp)
  have hd : ContDiffOn ℝ ∞ (fun p => ((A p).det)⁻¹) s :=
    (contDiffOn_det_of hA).inv fun p hp => det_ne_zero_of_mul_eq_one (hAB p hp)
  refine (hd.mul (contDiffOn_adjugate_of hA a b)).congr fun p hp => ?_
  rw [eq_inv_smul_adjugate (hAB p hp)]
  simp only [Matrix.smul_apply, smul_eq_mul]

end inverse

/-- Joint smoothness of a left-inverse metric family. -/
theorem contDiffOn_inv_joint {g ginv : ℝ → Metric n} {W : Set (ℝ × Pt n)}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => g p.1 i j p.2) W)
    (hinv : ∀ p ∈ W, metricMatrix (ginv p.1) p.2 * metricMatrix (g p.1) p.2 = 1) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => ginv p.1 i j p.2) W :=
  contDiffOn_left_inverse (A := fun p : ℝ × Pt n => metricMatrix (g p.1) p.2)
    (B := fun p : ℝ × Pt n => metricMatrix (ginv p.1) p.2) (fun a b => hg a b) hinv i j

/-- **First variation of the true inverse.** If `G_ε g_ε = 1` on `W` and `g_ε` is jointly `C^∞`, then
at every `(ε₀, y) ∈ W`: `∂_ε G^{ab} = -Σ_{c,d} G^{ac} h_{cd} G^{db}`, `h` the parameter derivative of `g`. -/
theorem hasDerivAt_param_inv {g ginv : ℝ → Metric n} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => g p.1 i j p.2) W)
    (hinv : ∀ p ∈ W, metricMatrix (ginv p.1) p.2 * metricMatrix (g p.1) p.2 = 1)
    {ε₀ : ℝ} {y : Pt n} (hy : (ε₀, y) ∈ W) {h : Metric n}
    (hh : ∀ i j, HasDerivAt (fun ε => g ε i j y) (h i j y) ε₀) (a b : Fin n) :
    HasDerivAt (fun ε => ginv ε a b y)
      (-∑ c, ∑ d, ginv ε₀ a c y * h c d y * ginv ε₀ d b y) ε₀ := by
  have hgi := contDiffOn_inv_joint hg hinv
  -- genuine derivatives of the inverse entries
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => deriv (fun ε => ginv ε i j y) ε₀ with hDdef
  have hD : ∀ i j, HasDerivAt (fun ε => ginv ε i j y) (D i j) ε₀ := fun i j =>
    hasDerivAt_param_of_joint hW (hgi i j) hy
  -- differentiate `Σ_c G_{ic} g_{cj} = δ_{ij}` (eventually constant in `ε`)
  have hc : ContinuousAt (fun ε : ℝ => (ε, y)) ε₀ := (continuous_id.prodMk continuous_const).continuousAt
  have hev : ∀ i j, (fun ε => ∑ c, ginv ε i c y * g ε c j y) =ᶠ[𝓝 ε₀]
      fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    intro i j
    filter_upwards [hc.preimage_mem_nhds (hW.mem_nhds hy)] with ε hε
    have := congrFun (congrFun (hinv (ε, y) hε) i) j
    simpa only [Matrix.mul_apply, metricMatrix, Matrix.of_apply] using this
  have hzero : ∀ i j, ∑ c, (D i c * g ε₀ c j y + ginv ε₀ i c y * h c j y) = 0 := by
    intro i j
    have h1 : HasDerivAt (fun ε => ∑ c, ginv ε i c y * g ε c j y)
        (∑ c, (D i c * g ε₀ c j y + ginv ε₀ i c y * h c j y)) ε₀ :=
      HasDerivAt.fun_sum fun c _ => (hD i c).mul (hh c j)
    have h2 : HasDerivAt (fun ε => ∑ c, ginv ε i c y * g ε c j y) 0 ε₀ :=
      (hasDerivAt_const ε₀ ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq (hev i j)
    exact h1.unique h2
  -- matrix form: `D g + G h = 0`, hence `D = -G h G`
  have hm : D * metricMatrix (g ε₀) y = -(metricMatrix (ginv ε₀) y * Matrix.of fun i j => h i j y) := by
    ext i j
    have := hzero i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, metricMatrix, Matrix.of_apply]
    rw [Finset.sum_add_distrib] at this
    linarith
  have hgG : metricMatrix (g ε₀) y * metricMatrix (ginv ε₀) y = 1 := mul_eq_one_comm.mp (hinv _ hy)
  have hDe : D = -(metricMatrix (ginv ε₀) y * (Matrix.of fun i j => h i j y) * metricMatrix (ginv ε₀) y) := by
    calc D = D * (metricMatrix (g ε₀) y * metricMatrix (ginv ε₀) y) := by rw [hgG, Matrix.mul_one]
      _ = (D * metricMatrix (g ε₀) y) * metricMatrix (ginv ε₀) y := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hm, Matrix.neg_mul]
  refine (hD a b).congr_deriv ?_
  rw [hDe]
  simp only [Matrix.neg_apply, Matrix.mul_apply, metricMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end ExactVacuumAtlas.Variation
end

section
open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas.EinsteinMaxwell

namespace ExactVacuumAtlas.Variation

variable {n : ℕ}

theorem contDiffOn_christoffel_joint {g ginv : ℝ → Metric n} {W : Set (ℝ × Pt n)} (hW : IsOpen W)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => g p.1 i j p.2) W)
    (hgi : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => ginv p.1 i j p.2) W) (a b c : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt n => christoffel (g p.1) (ginv p.1) a b c p.2) W := by
  unfold christoffel
  apply ContDiffOn.div_const
  apply ContDiffOn.sum
  intro k _
  exact (hgi a k).mul (((contDiffOn_pd_joint (Φ := fun ε => g ε k b) hW (hg k b) c).add
    (contDiffOn_pd_joint (Φ := fun ε => g ε k c) hW (hg k c) b)).sub
    (contDiffOn_pd_joint (Φ := fun ε => g ε b c) hW (hg b c) k))

section pointwise

variable {g ginv : ℝ → Metric n} {F : ℝ → TwoForm n} {h : Metric n} {f : TwoForm n} {y : Pt n}

theorem hasDerivAt_christoffel_of
    (hgi : ∀ i j, HasDerivAt (fun ε => ginv ε i j y) (invVar (ginv 0) h i j y) 0)
    (hpd : ∀ k i j, HasDerivAt (fun ε => pd k (g ε i j) y) (pd k (h i j) y) 0) (a b c : Fin n) :
    HasDerivAt (fun ε => christoffel (g ε) (ginv ε) a b c y) (chrVar (g 0) (ginv 0) h a b c y) 0 :=
  (HasDerivAt.fun_sum fun k _ => (hgi a k).mul (((hpd c k b).add (hpd b k c)).sub (hpd k b c))).div_const 2

end pointwise

section four

variable {g ginv : ℝ → Metric 4} {F : ℝ → TwoForm 4} {h : Metric 4} {f : TwoForm 4} {y : Pt 4}

end four

namespace FamilyData

variable {g ginv : ℝ → Metric n} {F : ℝ → TwoForm n} {W : Set (ℝ × Pt n)} {h : Metric n} {f : TwoForm n}

/-- `δ ginv = invVar ginv h` (true inverse; `δG = -G h G`). -/
theorem hasDerivAt_inv (hfam : FamilyData g ginv F W) (ht : IsTangent g F W h f) {y : Pt n}
    (hy : ((0 : ℝ), y) ∈ W) (a b : Fin n) :
    HasDerivAt (fun ε => ginv ε a b y) (invVar (ginv 0) h a b y) 0 :=
  hasDerivAt_param_inv hfam.isOpen hfam.smooth hfam.inv hy (ht.metric y hy) a b

theorem hasDerivAt_pd_metric (hfam : FamilyData g ginv F W) (ht : IsTangent g F W h f) {y : Pt n}
    (hy : ((0 : ℝ), y) ∈ W) (k i j : Fin n) :
    HasDerivAt (fun ε => pd k (g ε i j) y) (pd k (h i j) y) 0 :=
  hasDerivAt_pd_param (Φ := fun ε => g ε i j) hfam.isOpen (hfam.smooth i j) hy
    (fun z hz => ht.metric z hz i j) k

/-- `δΓ = chrVar g ginv h`. -/
theorem hasDerivAt_christoffel (hfam : FamilyData g ginv F W) (ht : IsTangent g F W h f) {y : Pt n}
    (hy : ((0 : ℝ), y) ∈ W) (a b c : Fin n) :
    HasDerivAt (fun ε => christoffel (g ε) (ginv ε) a b c y) (chrVar (g 0) (ginv 0) h a b c y) 0 :=
  hasDerivAt_christoffel_of (hfam.hasDerivAt_inv ht hy) (hfam.hasDerivAt_pd_metric ht hy) a b c

end FamilyData

namespace FamilyData

variable {g ginv : ℝ → Metric 4} {F : ℝ → TwoForm 4} {W : Set (ℝ × Pt 4)} {h : Metric 4} {f : TwoForm 4}

end FamilyData

end ExactVacuumAtlas.Variation
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Squared spatial radius. -/
def rsq (x : Pt 4) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

theorem rad_eq (x : Pt 4) : rad x = Real.sqrt (rsq x) := rfl

theorem contDiff_rsq : ContDiff ℝ ∞ rsq := by
  unfold rsq
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : Pt 4 => x i := fun i => by simpa using contDiff_pi.mp contDiff_id i
  exact (((h 1).pow 2).add ((h 2).pow 2)).add ((h 3).pow 2)

theorem continuous_rad : Continuous rad := by
  have : rad = fun x => Real.sqrt (rsq x) := rfl
  rw [this]; exact contDiff_rsq.continuous.sqrt

theorem contDiffAt_rad {x : Pt 4} (hx : 0 < rad x) : ContDiffAt ℝ ∞ rad x := by
  have hne : rsq x ≠ 0 := by
    intro h0; rw [rad_eq, h0, Real.sqrt_zero] at hx; exact lt_irrefl _ hx
  exact contDiff_rsq.contDiffAt.sqrt hne

theorem isOpen_famDom (m γ : ℝ) : IsOpen (famDom m γ) := by
  have hr : Continuous fun p : ℝ × Pt 4 => rad p.2 := continuous_rad.comp continuous_snd
  have h1 : IsOpen {p : ℝ × Pt 4 | 0 < rad p.2} := isOpen_lt continuous_const hr
  have h2 : IsOpen {p : ℝ × Pt 4 | 0 < rad p.2 - 2 * p.1 * m} :=
    isOpen_lt continuous_const (hr.sub ((continuous_const.mul continuous_fst).mul continuous_const))
  have h3 : IsOpen {p : ℝ × Pt 4 | 0 < rad p.2 + 2 * γ * p.1 * m} :=
    isOpen_lt continuous_const (hr.add ((continuous_const.mul continuous_fst).mul continuous_const))
  exact h1.inter (h2.inter h3)

theorem slice_famDom (m γ : ℝ) : {x : Pt 4 | ((0 : ℝ), x) ∈ famDom m γ} = Omega := by
  ext x
  simp [famDom, Omega]

/-- Diagonal coefficient of `h`: `2` on `00`, `2γ` on `ii`, `0` off the diagonal. -/
def hd (γ : ℝ) (i j : Fin 4) : ℝ := if i = j then (if i = 0 then 2 else 2 * γ) else 0

theorem hPert_eq (m γ : ℝ) (i j : Fin 4) : hPert m γ i j = fun x => hd γ i j * pot m x := by
  funext x; unfold hPert hd; split_ifs <;> ring

/-- `1 - 2εU = (r - 2εm)/r`. -/
theorem one_sub_eq {m ε : ℝ} {x : Pt 4} (hx : 0 < rad x) :
    1 - 2 * ε * pot m x = (rad x - 2 * ε * m) / rad x := by
  unfold pot; field_simp

theorem one_add_eq {m γ ε : ℝ} {x : Pt 4} (hx : 0 < rad x) :
    1 + 2 * γ * ε * pot m x = (rad x + 2 * γ * ε * m) / rad x := by
  unfold pot; field_simp

theorem famDom_pos {m γ : ℝ} {p : ℝ × Pt 4} (hp : p ∈ famDom m γ) :
    0 < rad p.2 ∧ 0 < 1 - 2 * p.1 * pot m p.2 ∧ 0 < 1 + 2 * γ * p.1 * pot m p.2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, ?_, ?_⟩
  · rw [one_sub_eq h1]; exact div_pos h2 h1
  · rw [one_add_eq h1]; exact div_pos h3 h1

theorem contDiffOn_pot_joint (m γ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt 4 => pot m p.2) (famDom m γ) := by
  intro p hp
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × Pt 4 => rad q.2) p :=
    (contDiffAt_rad hp.1).comp p contDiffAt_snd
  exact (contDiffAt_const.div hr hp.1.ne').contDiffWithinAt

theorem smooth_g (m γ : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt 4 => gFam m γ p.1 i j p.2) (famDom m γ) := by
  have h : (fun p : ℝ × Pt 4 => gFam m γ p.1 i j p.2) =
      fun p => eta 3 i j + p.1 * (hd γ i j * pot m p.2) := by
    funext p; simp only [gFam, hPert_eq]
  rw [h]
  exact contDiffOn_const.add (contDiffOn_fst.mul (contDiffOn_const.mul (contDiffOn_pot_joint m γ)))

theorem smooth_ginv (m γ : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Pt 4 => ginvFam m γ p.1 i j p.2) (famDom m γ) := by
  unfold ginvFam
  have hU := contDiffOn_pot_joint m γ
  split_ifs with hij hi0
  · refine contDiffOn_const.div ((contDiffOn_const.sub ((contDiffOn_const.mul contDiffOn_fst).mul hU))) ?_
    intro p hp; exact (famDom_pos hp).2.1.ne'
  · refine contDiffOn_const.div ((contDiffOn_const.add ((contDiffOn_const.mul contDiffOn_fst).mul hU))) ?_
    intro p hp; exact (famDom_pos hp).2.2.ne'
  · exact contDiffOn_const

/-- Diagonal entries of `g_ε`. -/
noncomputable def gdiag (m γ ε : ℝ) (x : Pt 4) (i : Fin 4) : ℝ :=
  if i = 0 then -(1 - 2 * ε * pot m x) else 1 + 2 * γ * ε * pot m x

theorem metricMatrix_g (m γ ε : ℝ) (x : Pt 4) :
    metricMatrix (gFam m γ ε) x = Matrix.diagonal (gdiag m γ ε x) := by
  ext i j
  simp only [metricMatrix, Matrix.of_apply, gFam, hPert, eta, Matrix.diagonal_apply, gdiag]
  split_ifs <;> ring

theorem neg_one_div_eq (a : ℝ) : -1 / a = (-a)⁻¹ := by rw [inv_neg, neg_div, one_div]

theorem metricMatrix_ginv (m γ ε : ℝ) (x : Pt 4) :
    metricMatrix (ginvFam m γ ε) x = Matrix.diagonal fun i => (gdiag m γ ε x i)⁻¹ := by
  ext i j
  simp only [metricMatrix, Matrix.of_apply, ginvFam, Matrix.diagonal_apply, gdiag]
  split_ifs <;> first | exact neg_one_div_eq _ | ring1

theorem gdiag_ne {m γ : ℝ} {p : ℝ × Pt 4} (hp : p ∈ famDom m γ) (i : Fin 4) :
    gdiag m γ p.1 p.2 i ≠ 0 := by
  have h := famDom_pos hp
  unfold gdiag; split_ifs
  · exact neg_ne_zero.mpr h.2.1.ne'
  · exact h.2.2.ne'

theorem inv_left {m γ : ℝ} {p : ℝ × Pt 4} (hp : p ∈ famDom m γ) :
    metricMatrix (ginvFam m γ p.1) p.2 * metricMatrix (gFam m γ p.1) p.2 = 1 := by
  rw [metricMatrix_g, metricMatrix_ginv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact inv_mul_cancel₀ (gdiag_ne hp i)

theorem gFam_zero (m γ : ℝ) : gFam m γ 0 = etaM := by
  funext i j x; simp [gFam, etaM]

theorem ginvFam_zero (m γ : ℝ) : ginvFam m γ 0 = etaM := by
  funext i j x
  simp only [ginvFam, etaM, eta, Matrix.diagonal_apply, mul_zero, zero_mul, sub_zero, add_zero]
  split_ifs <;> norm_num

theorem familyData (m γ : ℝ) :
    FamilyData (gFam m γ) (ginvFam m γ) (fun _ => 0) (famDom m γ) where
  isOpen := isOpen_famDom m γ
  smooth := smooth_g m γ
  smooth_F := fun _ _ => contDiffOn_const
  inv := fun _ hp => inv_left hp

theorem isTangent (m γ : ℝ) :
    IsTangent (gFam m γ) (fun _ => 0) (famDom m γ) (hPert m γ) 0 where
  metric := fun y _ i j => by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (hPert m γ i j y)).const_add (eta 3 i j)
    simpa [gFam] using h
  field := fun _ _ _ _ => hasDerivAt_const _ _

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Targets

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Background facts, the contraction `Γ⁽¹⁾(q₀)kk`, and the genuine `ε`-derivatives at `0` of the full geodesic and
null residuals along the moving points `q_ε(s)`; `FirstOrderRay` is exactly the vanishing of these derivatives. -/
def RayFirstVariation : Prop :=
  ∀ m γ b : ℝ, 0 < b →
    (∀ s : ℝ, (∀ μ : Fin 4, vel (q0 b) s μ = kVec μ) ∧ (∀ μ : Fin 4, acc (q0 b) s μ = 0) ∧
      rad (q0 b s) = Real.sqrt (b ^ 2 + s ^ 2) ∧ 0 < rad (q0 b s)) ∧
    (∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * kVec β = 0) ∧
    (∀ s : ℝ,
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 0 α β (q0 b s) * kVec α * kVec β =
        2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 1 α β (q0 b s) * kVec α * kVec β =
        (1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β =
        (1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
    ∀ ξ : ℝ → Pt 4, ContDiff ℝ 2 ξ →
      (∀ s : ℝ,
        (∀ μ : Fin 4, rayE m γ b ξ 0 s μ = 0) ∧
        rayN m γ b ξ 0 s = 0 ∧
        (∀ μ : Fin 4, HasDerivAt (fun ε => rayE m γ b ξ ε s μ)
          (acc ξ s μ + ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ μ α β (q0 b s) * kVec α * kVec β) 0) ∧
        HasDerivAt (fun ε => rayN m γ b ξ ε s)
          (∑ α : Fin 4, ∑ β : Fin 4, hPert m γ α β (q0 b s) * kVec α * kVec β +
            2 * ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * vel ξ s β) 0) ∧
      (FirstOrderRay m γ b ξ ↔
        (∀ s : ℝ, ∀ μ : Fin 4, deriv (fun ε => rayE m γ b ξ ε s μ) 0 = 0) ∧
        (∀ s : ℝ, deriv (fun ε => rayN m γ b ξ ε s) 0 = 0))

end AtlasLightBending.Targets
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem mem_famDom_zero {m γ : ℝ} {x : Pt 4} (hx : x ∈ Omega) : ((0 : ℝ), x) ∈ famDom m γ := by
  rw [← slice_famDom m γ] at hx; exact hx

theorem pd_etaM (c k b : Fin 4) (y : Pt 4) : pd c (etaM k b) y = 0 := pd_const _ c y

/-- `Γ[η] = 0` everywhere. -/
theorem christoffel_etaM (a b c : Fin 4) (y : Pt 4) : christoffel etaM etaM a b c y = 0 := by
  simp [christoffel, pd_etaM]

theorem chr1_eq (m γ : ℝ) (a b c : Fin 4) (x : Pt 4) :
    chr1 m γ a b c x = (∑ k : Fin 4, eta 3 a k *
      (pd c (hPert m γ k b) x + pd b (hPert m γ k c) x - pd k (hPert m γ b c) x)) / 2 := by
  simp [chr1, chrVar, pd_etaM, etaM]

theorem hasDerivAt_chr (m γ : ℝ) {x : Pt 4} (hx : x ∈ Omega) (a b c : Fin 4) :
    HasDerivAt (fun ε => christoffel (gFam m γ ε) (ginvFam m γ ε) a b c x) (chr1 m γ a b c x) 0 := by
  have h := (familyData m γ).hasDerivAt_christoffel (isTangent m γ) (mem_famDom_zero hx) a b c
  rwa [gFam_zero, ginvFam_zero] at h

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Spatial coordinate `x^k` (`0` for the time index). -/
def sp (k : Fin 4) (x : Pt 4) : ℝ := if k = 0 then 0 else x k

/-- Spatial Kronecker delta (`0` if either index is the time index). -/
def dl (i k : Fin 4) : ℝ := if k = 0 then 0 else if k = i then 1 else 0

/-- Explicit gradient `∂_k U = -m x^k / r³` (`0` for `k = 0`). -/
noncomputable def gU (m : ℝ) (k : Fin 4) (x : Pt 4) : ℝ := -m * sp k x / rad x ^ 3

theorem rsq_eq_sp (x : Pt 4) : rsq x = sp 1 x ^ 2 + sp 2 x ^ 2 + sp 3 x ^ 2 := by
  simp [rsq, sp]

theorem hasDerivAt_upd (x : Pt 4) (i j : Fin 4) :
    HasDerivAt (fun u => Function.update x i u j) (if j = i then 1 else 0) (x i) := by
  have h := hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) j
  simpa [Pi.single_apply] using h

theorem hasDerivAt_sp_slice (x : Pt 4) (i k : Fin 4) :
    HasDerivAt (fun u => sp k (Function.update x i u)) (dl i k) (x i) := by
  by_cases hk : k = 0
  · simp only [sp, dl, hk, ↓reduceIte]; exact hasDerivAt_const _ _
  · simp only [sp, dl, hk, ↓reduceIte]; exact hasDerivAt_upd x i k

theorem hasDerivAt_rsq_slice (x : Pt 4) (i : Fin 4) :
    HasDerivAt (fun u => rsq (Function.update x i u)) (2 * sp i x) (x i) := by
  have h := (((hasDerivAt_sp_slice x i 1).pow 2).add ((hasDerivAt_sp_slice x i 2).pow 2)).add
    ((hasDerivAt_sp_slice x i 3).pow 2)
  simp only [Function.update_eq_self] at h
  have e : (fun u => rsq (Function.update x i u)) =
      fun u => sp 1 (Function.update x i u) ^ 2 + sp 2 (Function.update x i u) ^ 2 +
        sp 3 (Function.update x i u) ^ 2 := by
    funext u; exact rsq_eq_sp _
  rw [e]
  apply h.congr_deriv
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp +decide [sp, dl]

theorem rsq_ne {x : Pt 4} (hx : x ∈ Omega) : rsq x ≠ 0 := by
  intro h0; have h1 : 0 < rad x := hx
  rw [rad_eq, h0, Real.sqrt_zero] at h1; exact lt_irrefl _ h1

theorem hasDerivAt_rad_slice {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) :
    HasDerivAt (fun u => rad (Function.update x i u)) (sp i x / rad x) (x i) := by
  have h := (hasDerivAt_rsq_slice x i).sqrt (by rw [Function.update_eq_self]; exact rsq_ne hx)
  rw [Function.update_eq_self] at h
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h' : HasDerivAt (fun u => rad (Function.update x i u)) (2 * sp i x / (2 * rad x)) (x i) := h
  refine h'.congr_deriv ?_
  field_simp

theorem hasDerivAt_pot_slice (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) :
    HasDerivAt (fun u => pot m (Function.update x i u)) (gU m i x) (x i) := by
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h := (hasDerivAt_const (x i) m).div (hasDerivAt_rad_slice hx i)
    (by simp only [Function.update_eq_self]; exact hr)
  simp only [Function.update_eq_self] at h
  have h' : HasDerivAt (fun u => pot m (Function.update x i u))
      ((0 * rad x - m * (sp i x / rad x)) / rad x ^ 2) (x i) := h
  refine h'.congr_deriv ?_
  unfold gU; field_simp; ring

theorem pd_pot (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (k : Fin 4) : pd k (pot m) x = gU m k x :=
  pd_eq_of_hasDerivAt (hasDerivAt_pot_slice m hx k)

theorem pd_hPert (m γ : ℝ) (c k b : Fin 4) (y : Pt 4) :
    pd c (hPert m γ k b) y = hd γ k b * pd c (pot m) y := by
  rw [hPert_eq]; unfold pd; exact deriv_const_mul_field _

/-- `etaD a = η_aa`. -/
def etaD (a : Fin 4) : ℝ := if a = 0 then -1 else 1

theorem sum_eta (a : Fin 4) (F : Fin 4 → ℝ) : ∑ k : Fin 4, eta 3 a k * F k = etaD a * F a := by
  simp [eta, Matrix.diagonal_apply, etaD]

/-- Explicit `Γ⁽¹⁾` on `Ω`. -/
noncomputable def C1 (m γ : ℝ) (a b c : Fin 4) (y : Pt 4) : ℝ :=
  etaD a * (hd γ a b * gU m c y + hd γ a c * gU m b y - hd γ b c * gU m a y) / 2

theorem chr1_omega (m γ : ℝ) {y : Pt 4} (hy : y ∈ Omega) (a b c : Fin 4) :
    chr1 m γ a b c y = C1 m γ a b c y := by
  rw [chr1_eq]
  simp only [pd_hPert, pd_pot m hy]
  rw [sum_eta a (fun k => hd γ k b * gU m c y + hd γ k c * gU m b y - hd γ b c * gU m k y)]
  rfl

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem hasDerivAt_q0 (b s : ℝ) (μ : Fin 4) : HasDerivAt (fun t => q0 b t μ) (kVec μ) s := by
  fin_cases μ
  · simpa [q0, kVec] using hasDerivAt_id' s
  · simpa [q0, kVec] using hasDerivAt_const s b
  · simpa [q0, kVec] using hasDerivAt_const s (0 : ℝ)
  · simpa [q0, kVec] using hasDerivAt_id' s

theorem vel_q0 (b s : ℝ) (μ : Fin 4) : vel (q0 b) s μ = kVec μ := (hasDerivAt_q0 b s μ).deriv

theorem acc_q0 (b s : ℝ) (μ : Fin 4) : acc (q0 b) s μ = 0 := by
  unfold acc; simp only [vel_q0]; exact deriv_const s _

theorem rad_q0 (b s : ℝ) : rad (q0 b s) = Real.sqrt (b ^ 2 + s ^ 2) := by
  simp [rad, q0]

theorem q0_mem {b : ℝ} (hb : 0 < b) (s : ℝ) : q0 b s ∈ Omega := by
  show 0 < rad (q0 b s); rw [rad_q0]; exact Real.sqrt_pos.mpr (by positivity)

theorem eta_kk : ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * kVec β = 0 := by
  simp [Fin.sum_univ_four, eta, Matrix.diagonal_apply, kVec]

theorem differentiable_comp {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (μ : Fin 4) :
    Differentiable ℝ fun t => ξ t μ := fun t => differentiableAt_pi.1 (hξ t) μ

theorem differentiable_vel {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (μ : Fin 4) :
    Differentiable ℝ fun t => vel ξ t μ := by
  have h : ContDiff ℝ (1 + 1) fun t => ξ t μ := by
    rw [one_add_one_eq_two]; exact contDiff_pi.1 hξ μ
  exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable one_ne_zero

theorem hasDerivAt_comp {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (s : ℝ) (μ : Fin 4) :
    HasDerivAt (fun t => ξ t μ) (vel ξ s μ) s := (differentiable_comp hξ μ s).hasDerivAt

theorem vel_qFam {b : ℝ} {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (ε s : ℝ) (μ : Fin 4) :
    vel (qFam b ξ ε) s μ = kVec μ + ε * vel ξ s μ := by
  have h := (hasDerivAt_q0 b s μ).add ((hasDerivAt_comp hξ s μ).const_mul ε)
  exact h.deriv

theorem acc_qFam {b : ℝ} {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (ε s : ℝ) (μ : Fin 4) :
    acc (qFam b ξ ε) s μ = ε * acc ξ s μ := by
  have hd : Differentiable ℝ ξ := hξ.differentiable two_ne_zero
  have e : (fun t => vel (qFam b ξ ε) t μ) = fun t => kVec μ + ε * vel ξ t μ := by
    funext t; exact vel_qFam hd ε t μ
  unfold acc; rw [e]
  exact (((differentiable_vel hξ μ s).hasDerivAt.const_mul ε).const_add (kVec μ)).deriv

theorem hasDerivAt_moving {G : ℝ × Pt 4 → ℝ} {p v : Pt 4} {a : ℝ}
    (hG : DifferentiableAt ℝ G ((0 : ℝ), p)) (h1 : HasDerivAt (fun ε => G (ε, p)) a 0)
    (h2 : ∀ t : ℝ, G ((0 : ℝ), p + t • v) = G ((0 : ℝ), p)) :
    HasDerivAt (fun ε => G (ε, p + ε • v)) a 0 := by
  set L := fderiv ℝ G ((0 : ℝ), p)
  have hF : HasFDerivAt G L ((0 : ℝ), p) := hG.hasFDerivAt
  have hc : HasDerivAt (fun ε : ℝ => ((ε, p + ε • v) : ℝ × Pt 4)) ((1 : ℝ), v) 0 := by
    have := (hasDerivAt_id (0 : ℝ)).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    simpa using this
  have hc1 : HasDerivAt (fun ε : ℝ => ((ε, p) : ℝ × Pt 4)) ((1 : ℝ), (0 : Pt 4)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have hc2 : HasDerivAt (fun t : ℝ => (((0 : ℝ), p + t • v) : ℝ × Pt 4)) ((0 : ℝ), v) 0 := by
    have := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
    simpa using this
  have e := hF.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have e1 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hc1 rfl
  have e2 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hc2 (by simp)
  have ha : L ((1 : ℝ), (0 : Pt 4)) = a := e1.unique h1
  have hconst : (G ∘ fun t : ℝ => (((0 : ℝ), p + t • v) : ℝ × Pt 4)) = fun _ => G ((0 : ℝ), p) := by
    funext t; exact h2 t
  have hz : L ((0 : ℝ), v) = 0 := by
    rw [hconst] at e2; exact e2.unique (hasDerivAt_const _ _)
  have hsplit : (((1 : ℝ), v) : ℝ × Pt 4) = ((1 : ℝ), (0 : Pt 4)) + ((0 : ℝ), v) := by simp
  have : L ((1 : ℝ), v) = a := by rw [hsplit, map_add, ha, hz, add_zero]
  rw [← this]; exact e

theorem differentiableAt_joint {m γ : ℝ} {F : ℝ × Pt 4 → ℝ} (hF : ContDiffOn ℝ ∞ F (famDom m γ))
    {y : Pt 4} (hy : y ∈ Omega) : DifferentiableAt ℝ F ((0 : ℝ), y) :=
  (hF.contDiffAt ((isOpen_famDom m γ).mem_nhds (mem_famDom_zero hy))).differentiableAt (by simp)

theorem christoffel_zero (m γ : ℝ) (a b c : Fin 4) (y : Pt 4) :
    christoffel (gFam m γ 0) (ginvFam m γ 0) a b c y = 0 := by
  rw [gFam_zero, ginvFam_zero]; exact christoffel_etaM a b c y

theorem hasDerivAt_chr_moving (m γ : ℝ) {b : ℝ} (hb : 0 < b) {ξ : ℝ → Pt 4} (s : ℝ) (μ α β : Fin 4) :
    HasDerivAt (fun ε => christoffel (gFam m γ ε) (ginvFam m γ ε) μ α β (qFam b ξ ε s))
      (chr1 m γ μ α β (q0 b s)) 0 := by
  have hJ := contDiffOn_christoffel_joint (isOpen_famDom m γ) (smooth_g m γ) (smooth_ginv m γ) μ α β
  exact hasDerivAt_moving (G := fun p : ℝ × Pt 4 => christoffel (gFam m γ p.1) (ginvFam m γ p.1) μ α β p.2)
    (differentiableAt_joint hJ (q0_mem hb s)) (hasDerivAt_chr m γ (q0_mem hb s) μ α β)
    (fun t => by simp only [christoffel_zero])

theorem hasDerivAt_g_moving (m γ : ℝ) {b : ℝ} (hb : 0 < b) {ξ : ℝ → Pt 4} (s : ℝ) (α β : Fin 4) :
    HasDerivAt (fun ε => gFam m γ ε α β (qFam b ξ ε s)) (hPert m γ α β (q0 b s)) 0 := by
  exact hasDerivAt_moving (G := fun p : ℝ × Pt 4 => gFam m γ p.1 α β p.2)
    (differentiableAt_joint (smooth_g m γ α β) (q0_mem hb s))
    ((isTangent m γ).metric _ (mem_famDom_zero (q0_mem hb s)) α β)
    (fun t => by simp [gFam])

theorem hasDerivAt_vel_qFam {b : ℝ} {ξ : ℝ → Pt 4} (hξ : Differentiable ℝ ξ) (s : ℝ) (α : Fin 4) :
    HasDerivAt (fun ε => vel (qFam b ξ ε) s α) (vel ξ s α) 0 := by
  have e : (fun ε => vel (qFam b ξ ε) s α) = fun ε => kVec α + ε * vel ξ s α := by
    funext ε; exact vel_qFam hξ ε s α
  rw [e]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (vel ξ s α)).const_add (kVec α)

theorem rayE_zero (m γ b : ℝ) {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (s : ℝ) (μ : Fin 4) :
    rayE m γ b ξ 0 s μ = 0 := by
  simp [rayE, acc_qFam hξ, christoffel_zero]

theorem rayN_zero (m γ b : ℝ) {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (s : ℝ) :
    rayN m γ b ξ 0 s = 0 := by
  have hd : Differentiable ℝ ξ := hξ.differentiable two_ne_zero
  simp only [rayN, vel_qFam hd, zero_mul, add_zero, gFam_zero]
  exact eta_kk

theorem hasDerivAt_rayE (m γ : ℝ) {b : ℝ} (hb : 0 < b) {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (s : ℝ)
    (μ : Fin 4) :
    HasDerivAt (fun ε => rayE m γ b ξ ε s μ)
      (acc ξ s μ + ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ μ α β (q0 b s) * kVec α * kVec β) 0 := by
  have hd : Differentiable ℝ ξ := hξ.differentiable two_ne_zero
  have hA : HasDerivAt (fun ε => acc (qFam b ξ ε) s μ) (acc ξ s μ) 0 := by
    have e : (fun ε => acc (qFam b ξ ε) s μ) = fun ε => ε * acc ξ s μ := by
      funext ε; exact acc_qFam hξ ε s μ
    rw [e]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const (acc ξ s μ)
  have hT : ∀ α β : Fin 4, HasDerivAt
      (fun ε => christoffel (gFam m γ ε) (ginvFam m γ ε) μ α β (qFam b ξ ε s) *
        vel (qFam b ξ ε) s α * vel (qFam b ξ ε) s β)
      (chr1 m γ μ α β (q0 b s) * kVec α * kVec β) 0 := by
    intro α β
    have h := ((hasDerivAt_chr_moving m γ hb (ξ := ξ) s μ α β).fun_mul
      (hasDerivAt_vel_qFam (b := b) hd s α)).fun_mul (hasDerivAt_vel_qFam (b := b) hd s β)
    refine h.congr_deriv ?_
    simp [vel_qFam hd, christoffel_zero]
  have hS := hA.add (HasDerivAt.fun_sum (u := Finset.univ) fun α _ => HasDerivAt.fun_sum (u := Finset.univ) fun β _ => hT α β)
  exact hS

theorem hasDerivAt_rayN (m γ : ℝ) {b : ℝ} (hb : 0 < b) {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (s : ℝ) :
    HasDerivAt (fun ε => rayN m γ b ξ ε s)
      (∑ α : Fin 4, ∑ β : Fin 4, hPert m γ α β (q0 b s) * kVec α * kVec β +
        2 * ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * vel ξ s β) 0 := by
  have hd : Differentiable ℝ ξ := hξ.differentiable two_ne_zero
  have hT : ∀ α β : Fin 4, HasDerivAt
      (fun ε => gFam m γ ε α β (qFam b ξ ε s) * vel (qFam b ξ ε) s α * vel (qFam b ξ ε) s β)
      (hPert m γ α β (q0 b s) * kVec α * kVec β +
        (eta 3 α β * vel ξ s α * kVec β + eta 3 α β * kVec α * vel ξ s β)) 0 := by
    intro α β
    have h := ((hasDerivAt_g_moving m γ hb (ξ := ξ) s α β).fun_mul
      (hasDerivAt_vel_qFam (b := b) hd s α)).fun_mul (hasDerivAt_vel_qFam (b := b) hd s β)
    refine h.congr_deriv ?_
    simp [vel_qFam hd, gFam]; ring
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun α _ => HasDerivAt.fun_sum (u := Finset.univ) fun β _ => hT α β
  refine hS.congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  congr 1
  have hsym : ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * vel ξ s α * kVec β =
      ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * vel ξ s β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [show eta 3 β α = eta 3 α β from by
      unfold eta; rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases h : α = β
      · subst h; rfl
      · simp [h, Ne.symm h]]
    ring
  rw [hsym]; ring

theorem gU_q0 (m b s : ℝ) (k : Fin 4) :
    gU m k (q0 b s) = -m * sp k (q0 b s) / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  rw [gU, rad_q0]

theorem contraction (m γ : ℝ) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 0 α β (q0 b s) * kVec α * kVec β =
        2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 1 α β (q0 b s) * kVec α * kVec β =
        (1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β =
        (1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  simp only [chr1_omega m γ (q0_mem hb s), C1, gU_q0]
  simp +decide only [Fin.sum_univ_four, etaD, hd, sp, q0, kVec, Fin.isValue, ↓reduceIte]
  simp only [show (![s, b, 0, s] : Pt 4) 0 = s by rfl,
    show (![s, b, 0, s] : Pt 4) 1 = b by rfl,
    show (![s, b, 0, s] : Pt 4) 2 = 0 by rfl,
    show (![s, b, 0, s] : Pt 4) 3 = s by rfl,
    show (![1, 0, 0, 1] : Pt 4) 0 = 1 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 1 = 0 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 2 = 0 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 3 = 1 by rfl] 
  norm_num <;> repeat' apply And.intro
  all_goals ring

end AtlasLightBending.Proofs
end

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending
open AtlasLightBending.Proofs

theorem solution :
  ∀ m γ b : ℝ, 0 < b →
    (∀ s : ℝ, (∀ μ : Fin 4, vel (q0 b) s μ = kVec μ) ∧ (∀ μ : Fin 4, acc (q0 b) s μ = 0) ∧
      rad (q0 b s) = Real.sqrt (b ^ 2 + s ^ 2) ∧ 0 < rad (q0 b s)) ∧
    (∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * kVec β = 0) ∧
    (∀ s : ℝ,
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 0 α β (q0 b s) * kVec α * kVec β =
        2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 1 α β (q0 b s) * kVec α * kVec β =
        (1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β =
        (1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
    ∀ ξ : ℝ → Pt 4, ContDiff ℝ 2 ξ →
      (∀ s : ℝ,
        (∀ μ : Fin 4, rayE m γ b ξ 0 s μ = 0) ∧
        rayN m γ b ξ 0 s = 0 ∧
        (∀ μ : Fin 4, HasDerivAt (fun ε => rayE m γ b ξ ε s μ)
          (acc ξ s μ + ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ μ α β (q0 b s) * kVec α * kVec β) 0) ∧
        HasDerivAt (fun ε => rayN m γ b ξ ε s)
          (∑ α : Fin 4, ∑ β : Fin 4, hPert m γ α β (q0 b s) * kVec α * kVec β +
            2 * ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * vel ξ s β) 0) ∧
      (FirstOrderRay m γ b ξ ↔
        (∀ s : ℝ, ∀ μ : Fin 4, deriv (fun ε => rayE m γ b ξ ε s μ) 0 = 0) ∧
        (∀ s : ℝ, deriv (fun ε => rayN m γ b ξ ε s) 0 = 0)) := by
  intro m γ b hb
  refine ⟨fun s => ⟨vel_q0 b s, acc_q0 b s, rad_q0 b s, q0_mem hb s⟩, eta_kk,
    fun s => contraction m γ hb s, fun ξ hξ => ⟨fun s => ⟨rayE_zero m γ b hξ s,
      rayN_zero m γ b hξ s, hasDerivAt_rayE m γ hb hξ s, hasDerivAt_rayN m γ hb hξ s⟩, ?_⟩⟩
  simp only [(hasDerivAt_rayE m γ hb hξ _ _).deriv, (hasDerivAt_rayN m γ hb hξ _).deriv]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hξ, h.1, h.2⟩⟩
