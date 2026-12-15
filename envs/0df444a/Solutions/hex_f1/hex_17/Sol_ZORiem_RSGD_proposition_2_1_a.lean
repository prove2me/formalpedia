-- Prove2me | solution 1 for ZORiem.RSGD.proposition_2_1_a
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:44:17.429865+00:00
-- url     : https://prove2.me/submissions/fd68c7f7-38f7-4713-b06b-ef0744d6841c

import Mathlib
import Definitions.hex_7c.hex_56.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.hex_35.hex_30.Def_ProjLikeRetr_Retractor_tangentBundle
import Definitions.hex_e8.hex_4e.Def_ZORiem_RGD_IsRetraction
import Definitions.hex_6b.hex_5d.Def_ZORiem_RGD_rgrad
import Definitions.hex_78.hex_ac.Def_ZORiem_RGD_zoGrad

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace
open Real


lemma g4 : ∫ x, x^4 ∂(gaussianReal 0 1) = 3 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal, smul_eq_mul]
  have h : ∀ x : ℝ, (√(2 * π * ((1:NNReal):ℝ)))⁻¹ * rexp (-(x - 0) ^ 2 / (2 * ((1:NNReal):ℝ))) * x ^ 4
      = (√(2*π))⁻¹ * (|x| ^ (4:ℝ) * rexp (-(1/2) * |x| ^ 2)) := by
    intro x
    have : |x| ^ (4:ℝ) = x ^ 4 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; exact (pow_abs x 4).symm ▸ (by simp [pow_abs, Even.pow_abs (by decide : Even 4)])
    rw [this, sq_abs]; simp; ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_comp_abs (f := fun y => y ^ (4:ℝ) * rexp (-(1/2) * y ^ 2))]
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Real.Gamma ((4 + 1) / 2) = 3 * √π / 4 := by
    have := Real.Gamma_nat_add_one_add_half 1
    norm_num [Nat.doubleFactorial] at this ⊢
    rw [show (5:ℝ)/2 = 1 + 1 + 1/2 by norm_num]; linarith
  have hb : ((1:ℝ)/2) ^ (-(4+1)/(2:ℝ)) = 4 * √2 := by
    have hx : 0 < ((1:ℝ)/2) ^ (-(4+1)/(2:ℝ)) := by positivity
    have h2 : (((1:ℝ)/2) ^ (-(4+1)/(2:ℝ)))^2 = 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (4 * √2)^2 = 32 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (pow_left_inj₀ hx.le (by positivity) (by norm_num)).1 (h2.trans h3.symm)
  simp only [Real.rpow_two] at this
  rw [this, hb, h5]
  have : √(2*π) = √2 * √π := Real.sqrt_mul (by norm_num) _
  rw [this]
  have h2 : 0 < √2 := by positivity
  have h3 : 0 < √π := by positivity
  field_simp


lemma g2 : ∫ x, x^2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  have hm := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simp [hm] at h
  simpa using h

lemma g_int (k : ℕ) : Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have := (ProbabilityTheory.IsGaussian.memLp_id (gaussianReal 0 1) k (by simp)).integrable_norm_pow hk.ne'
  exact Integrable.mono' this (by fun_prop) (ae_of_all _ fun x => by simp)

lemma pi_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    Integrable (fun x : ι → ℝ => x a ^ 2 * x b ^ 2) (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    ∫ x : ι → ℝ, x a ^ 2 * x b ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = if a = b then 3 else 1 := by
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    have e : ∀ x : ι → ℝ, x a ^ 2 * x a ^ 2 = (fun t : ℝ => t ^ 4) (x a) := fun x => by ring
    simp_rw [e]
    exact ⟨integrable_comp_eval (f := fun t : ℝ => t ^ 4) (i := a) (μ := fun _ : ι => gaussianReal 0 1) (g_int 4), by rw [integral_comp_eval (f := fun t : ℝ => t ^ 4) (i := a) (μ := fun _ : ι => gaussianReal 0 1) (by fun_prop)]; exact g4⟩
  · simp only [hab, if_false]
    have hind := (iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ => fun t : ℝ => t ^ 2)
      (fun _ => by fun_prop)).indepFun hab
    have h1 : Integrable (fun x : ι → ℝ => x a ^ 2) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      integrable_comp_eval (f := fun t : ℝ => t ^ 2) (i := a) (μ := fun _ : ι => gaussianReal 0 1) (g_int 2)
    have h2 : Integrable (fun x : ι → ℝ => x b ^ 2) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      integrable_comp_eval (f := fun t : ℝ => t ^ 2) (i := b) (μ := fun _ : ι => gaussianReal 0 1) (g_int 2)
    refine ⟨hind.integrable_mul h1 h2, ?_⟩
    have := hind.integral_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable
    refine (this.trans ?_)
    rw [integral_comp_eval (f := fun t : ℝ => t ^ 2) (i := a) (μ := fun _ : ι => gaussianReal 0 1) (by fun_prop), integral_comp_eval (f := fun t : ℝ => t ^ 2) (i := b) (μ := fun _ : ι => gaussianReal 0 1) (by fun_prop), g2]
    norm_num

lemma pi_moments {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    ∫ x, (∑ a ∈ J, x a ^ 2) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (J.card : ℝ) ^ 2 + 2 * J.card := by
  have e : ∀ x : ι → ℝ, (∑ a ∈ J, x a ^ 2) ^ 2 = ∑ a ∈ J, ∑ b ∈ J, x a ^ 2 * x b ^ 2 := by
    intro x; rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => (pi_pair a b).1))]
  have : ∀ a ∈ J, ∫ x : ι → ℝ, ∑ b ∈ J, x a ^ 2 * x b ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = ∑ b ∈ J, if a = b then (3:ℝ) else 1 := by
    intro a _
    rw [integral_finset_sum _ (fun b _ => (pi_pair a b).1)]
    exact Finset.sum_congr rfl fun b _ => (pi_pair a b).2
  rw [Finset.sum_congr rfl this]
  have h2 : ∀ a ∈ J, ∑ b ∈ J, (if a = b then (3:ℝ) else 1) = J.card + 2 := by
    intro a ha
    have : ∀ b, (if a = b then (3:ℝ) else 1) = 1 + if a = b then 2 else 0 := by
      intro b; split_ifs <;> norm_num
    simp_rw [this]
    rw [Finset.sum_add_distrib]; simp [ha]
  rw [Finset.sum_congr rfl h2]; simp; ring

lemma pi_moment1 {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    ∫ x, (∑ a ∈ J, x a ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (J.card : ℝ) := by
  have : ∀ a ∈ J, ∫ x : ι → ℝ, x a ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 := by
    intro a _
    rw [integral_comp_eval (f := fun t : ℝ => t ^ 2) (i := a) (μ := fun _ : ι => gaussianReal 0 1) (by fun_prop), g2]
  rw [integral_finset_sum _ (fun a _ => integrable_comp_eval (f := fun t : ℝ => t ^ 2) (i := a) (μ := fun _ : ι => gaussianReal 0 1) (g_int 2)),
    Finset.sum_congr rfl this]
  simp
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma norm_proj_sq (T : Submodule ℝ E) {ι : Type*} [Fintype ι] (b₀ : OrthonormalBasis ι ℝ T) (u : E) :
    ‖T.starProjection u‖ ^ 2 = ∑ j, ⟪(b₀ j : E), u⟫_ℝ ^ 2 := by
  have h1 : ‖T.starProjection u‖ = ‖T.orthogonalProjectionOnto u‖ := by
    rw [Submodule.starProjection]; simp
  rw [h1, ← b₀.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] 
  simp [Real.norm_eq_abs, sq_abs]

lemma gauss_proj_moments (T : Submodule ℝ E) :
    (∫ u, ‖T.starProjection u‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ T) ∧
    (∫ u, ‖T.starProjection u‖ ^ 4 ∂(stdGaussian E) = (Module.finrank ℝ T : ℝ) ^ 2 + 2 * Module.finrank ℝ T) := by
  classical
  set d := Module.finrank ℝ T with hd
  set n := Module.finrank ℝ E with hn
  have hdn : d ≤ n := Submodule.finrank_le T
  let b₀ : OrthonormalBasis (Fin d) ℝ T := stdOrthonormalBasis ℝ T
  let v : Fin n → E := fun i => if h : i.val < d then (b₀ ⟨i.val, h⟩ : E) else 0
  let s : Set (Fin n) := {i | i.val < d}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi := i.2; have hj := j.2
    simp only [s, Set.mem_setOf_eq] at hi hj
    simp only [Set.domRestrict_apply, v, hi, hj, dite_true]
    have := (orthonormal_iff_ite.1 b₀.orthonormal) ⟨i.1.val, hi⟩ ⟨j.1.val, hj⟩
    rw [show ⟪(b₀ ⟨i.1.val, hi⟩ : E), (b₀ ⟨j.1.val, hj⟩ : E)⟫_ℝ = ⟪b₀ ⟨i.1.val, hi⟩, b₀ ⟨j.1.val, hj⟩⟫_ℝ from rfl, this]
    simp [Subtype.ext_iff, Fin.ext_iff]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin n) (by simp [n]) hv
  let ι : Fin d → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.2 hdn⟩
  have hι : Function.Injective ι := fun a b h => by simpa [ι, Fin.ext_iff] using h
  have hbι : ∀ j, b (ι j) = (b₀ j : E) := by
    intro j
    have : ι j ∈ s := j.2
    rw [hb _ this]; simp [v, ι]
  set J : Finset (Fin n) := Finset.univ.image ι with hJ
  have hJc : J.card = d := by rw [hJ, Finset.card_image_of_injective _ hι]; simp
  have key : ∀ x : Fin n → ℝ, ‖T.starProjection (∑ i, x i • b i)‖ ^ 2 = ∑ a ∈ J, x a ^ 2 := by
    intro x
    rw [norm_proj_sq T b₀, hJ, Finset.sum_image (fun a _ b _ h => hι h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hbι j]
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  have hmap := stdGaussian_eq_map_pi_orthonormalBasis (E := E) b
  have hmeas : Measurable (fun x : Fin n → ℝ => ∑ i, x i • b i) := by fun_prop
  have hint : ∀ g : E → ℝ, Continuous g → ∫ u, g u ∂(stdGaussian E) =
      ∫ x, g (∑ i, x i • b i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro g hg
    rw [hmap, integral_map hmeas.aemeasurable hg.aestronglyMeasurable]
  have hc : ∀ k : ℕ, Continuous (fun u : E => ‖T.starProjection u‖ ^ k) := by
    intro k; fun_prop
  constructor
  · rw [hint _ (hc 2)]
    simp_rw [key]
    rw [pi_moment1, hJc]
  · rw [hint _ (hc 4)]
    have : ∀ x : Fin n → ℝ, ‖T.starProjection (∑ i, x i • b i)‖ ^ 4 = (∑ a ∈ J, x a ^ 2) ^ 2 := by
      intro x; rw [← key x]; ring
    simp_rw [this]
    rw [pi_moments, hJc]
end

namespace ProjLikeRetr.Projective

open ProjLikeRetr.Retractor Filter Topology

set_option linter.unusedSectionVars false

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- the coordinate space -/
abbrev FF (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- the coordinate slice subspace `{z | z i = 0 for i ≥ d}` -/
def Sd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) : Submodule ℝ (FF E) where
  carrier := {z | ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → z i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

omit [FiniteDimensional ℝ E] in
theorem mem_Sd {d : ℕ} {z : FF E} : z ∈ Sd E d ↔ ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → z i = 0 :=
  Iff.rfl

/-- A chart -/
structure Chart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) where
  φ : OpenPartialHomeomorph E (FF E)
  hk : 1 ≤ k
  h1 : ContDiffOn ℝ (k : WithTop ℕ∞) φ φ.source
  h2 : ContDiffOn ℝ (k : WithTop ℕ∞) φ.symm φ.target

variable {k : ℕ} (c : Chart E k)

/-- derivative of chart -/
noncomputable def Chart.L (y : E) : E →L[ℝ] FF E := fderiv ℝ c.φ y
/-- derivative of inverse chart at the image point -/
noncomputable def Chart.R (y : E) : FF E →L[ℝ] E := fderiv ℝ c.φ.symm (c.φ y)

theorem Chart.hasFDerivAt_L {y : E} (hy : y ∈ c.φ.source) : HasFDerivAt c.φ (c.L y) y := by
  have h := c.h1.contDiffAt (c.φ.open_source.mem_nhds hy)
  exact (h.differentiableAt (by exact_mod_cast Nat.one_le_iff_ne_zero.mp c.hk)).hasFDerivAt

theorem Chart.hasFDerivAt_R {y : E} (hy : y ∈ c.φ.source) : HasFDerivAt c.φ.symm (c.R y) (c.φ y) := by
  have h := c.h2.contDiffAt (c.φ.open_target.mem_nhds (c.φ.map_source hy))
  exact (h.differentiableAt (by exact_mod_cast Nat.one_le_iff_ne_zero.mp c.hk)).hasFDerivAt

theorem Chart.L_R {y : E} (hy : y ∈ c.φ.source) (z : FF E) : c.L y (c.R y z) = z := by
  have h1 : HasFDerivAt c.φ (c.L y) (c.φ.symm (c.φ y)) := by
    rw [c.φ.left_inv hy]; exact c.hasFDerivAt_L hy
  have h2 := h1.comp (c.φ y) (c.hasFDerivAt_R hy)
  have h3 : HasFDerivAt (c.φ ∘ c.φ.symm) (ContinuousLinearMap.id ℝ (FF E)) (c.φ y) := by
    apply (hasFDerivAt_id (c.φ y)).congr_of_eventuallyEq
    filter_upwards [c.φ.open_target.mem_nhds (c.φ.map_source hy)] with w hw
    simp [c.φ.right_inv hw]
  have := h2.unique h3
  have := congrArg (fun f => f z) this
  simpa using this

theorem Chart.R_L {y : E} (hy : y ∈ c.φ.source) (w : E) : c.R y (c.L y w) = w := by
  have h2 := (c.hasFDerivAt_R hy).comp y (c.hasFDerivAt_L hy)
  have h3 : HasFDerivAt (c.φ.symm ∘ c.φ) (ContinuousLinearMap.id ℝ E) y := by
    apply (hasFDerivAt_id y).congr_of_eventuallyEq
    filter_upwards [c.φ.open_source.mem_nhds hy] with w hw
    simp [c.φ.left_inv hw]
  have := h2.unique h3
  have := congrArg (fun f => f w) this
  simpa using this



theorem cone_sub_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Submodule ℝ V) {p : V} (hp : p ∈ S) : tangentConeAt ℝ (S : Set V) p ⊆ S := by
  intro v hv
  obtain ⟨α, l, hl, cc, dd, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hclosed : IsClosed (S : Set V) := Submodule.closed_of_finiteDimensional S
  refine hclosed.mem_of_tendsto hcd ?_
  filter_upwards [hds] with n hn
  have : dd n ∈ S := by
    have := S.sub_mem hn hp
    simpa using this
  exact S.smul_mem _ this

variable {d : ℕ}

theorem Chart.curve (y : E) (hy : y ∈ c.φ.source) (v : FF E) :
    HasDerivAt (fun t : ℝ => c.φ.symm (c.φ y + t • v)) (c.R y v) 0 := by
  have h1 : HasFDerivAt c.φ.symm (c.R y) (c.φ y + (0:ℝ) • v) := by
    simpa using c.hasFDerivAt_R hy
  have h2 : HasDerivAt (fun t : ℝ => c.φ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (c.φ y)
  exact h1.comp_hasDerivAt (0:ℝ) h2

theorem Chart.curve_mem {M : Set E} (hs : M ∩ c.φ.source = {x | x ∈ c.φ.source ∧ ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → c.φ x i = 0})
    (y : E) (hy : y ∈ c.φ.source) (v : FF E) (hv : v ∈ Sd E d) (hyM : y ∈ M) :
    ∀ᶠ t : ℝ in 𝓝 0, c.φ.symm (c.φ y + t • v) ∈ M ∧ c.φ.symm (c.φ y + t • v) ∈ c.φ.source := by
  have hcont : Continuous (fun t : ℝ => c.φ y + t • v) := by fun_prop
  have h0 : c.φ y + (0:ℝ) • v ∈ c.φ.target := by simpa using c.φ.map_source hy
  have hev : ∀ᶠ t : ℝ in 𝓝 0, c.φ y + t • v ∈ c.φ.target :=
    hcont.continuousAt.eventually (c.φ.open_target.mem_nhds h0)
  filter_upwards [hev] with t ht
  have hsrc := c.φ.map_target ht
  refine ⟨?_, hsrc⟩
  have : c.φ.symm (c.φ y + t • v) ∈ M ∩ c.φ.source := by
    rw [hs]
    refine ⟨hsrc, ?_⟩
    intro i hi
    rw [c.φ.right_inv ht]
    have hyS : c.φ y ∈ Sd E d := by
      have : y ∈ M ∩ c.φ.source := ⟨hyM, hy⟩
      rw [hs] at this
      exact this.2
    exact (Sd E d).add_mem hyS ((Sd E d).smul_mem t hv) i hi
  exact this.1

theorem Chart.mem_M_iff {M : Set E} (hs : M ∩ c.φ.source = {x | x ∈ c.φ.source ∧ ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → c.φ x i = 0})
    {y : E} (hy : y ∈ c.φ.source) : y ∈ M ↔ c.φ y ∈ Sd E d := by
  constructor
  · intro h
    have : y ∈ M ∩ c.φ.source := ⟨h, hy⟩
    rw [hs] at this
    exact this.2
  · intro h
    have : y ∈ {x | x ∈ c.φ.source ∧ ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → c.φ x i = 0} := ⟨hy, h⟩
    rw [← hs] at this
    exact this.1

theorem Chart.tangentSpace_eq {M : Set E} (hs : M ∩ c.φ.source = {x | x ∈ c.φ.source ∧ ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → c.φ x i = 0})
    {y : E} (hy : y ∈ c.φ.source) (hyM : y ∈ M) :
    tangentSpace M y = (Sd E d).comap (c.L y : E →ₗ[ℝ] FF E) := by
  apply le_antisymm
  · unfold tangentSpace
    rw [Submodule.span_le]
    intro v hv
    have hv' : v ∈ tangentConeAt ℝ (M ∩ c.φ.source) y := by
      rwa [tangentConeAt_inter_nhds (c.φ.open_source.mem_nhds hy)]
    have h := ((c.hasFDerivAt_L hy).hasFDerivWithinAt (s := M ∩ c.φ.source)).mapsTo_tangent_cone hv'
    have hyS : c.φ y ∈ Sd E d := (c.mem_M_iff hs hy).mp hyM
    have hsub : c.φ '' (M ∩ c.φ.source) ⊆ (Sd E d : Set (FF E)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (c.mem_M_iff hs hx.2).mp hx.1
    have := cone_sub_mem (Sd E d) hyS (tangentConeAt_mono hsub h)
    exact this
  · intro w hw
    apply Submodule.subset_span
    have hLw : c.L y w ∈ Sd E d := hw
    have hder := c.curve y hy (c.L y w)
    rw [c.R_L hy] at hder
    have hslope := hder.tendsto_slope_zero
    have hmem := c.curve_mem hs y hy (c.L y w) hLw hyM
    apply mem_tangentConeAt_of_seq (𝓝[≠] (0:ℝ)) (fun t => t⁻¹)
      (fun t => c.φ.symm (c.φ y + t • c.L y w) - y)
    · have := hder.continuousAt.tendsto
      simp only [zero_smul, add_zero, c.φ.left_inv hy] at this
      have := this.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this.sub_const y
    · filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      simpa using ht.1
    · simpa [c.φ.left_inv hy] using hslope

theorem finrank_Sd (d : ℕ) (hd : d ≤ Module.finrank ℝ E) : Module.finrank ℝ (Sd E d) = d := by
  let ψ : (Fin d → ℝ) →ₗ[ℝ] FF E :=
    { toFun := fun w => WithLp.toLp 2 (fun i => if h : i.val < d then w ⟨i.val, h⟩ else 0)
      map_add' := by intro a b; ext i; by_cases h : i.val < d <;> simp [h]
      map_smul' := by intro c a; ext i; by_cases h : i.val < d <;> simp [h] }
  have hinj : Function.Injective ψ := by
    intro a b hab
    ext j
    have := congrArg (fun z : FF E => z ⟨j.val, lt_of_lt_of_le j.2 hd⟩) hab
    simpa [ψ, j.2] using this
  have hrange : LinearMap.range ψ = Sd E d := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩ i hi
      simp [ψ, not_lt.2 hi]
    · intro hz
      refine ⟨fun j => z ⟨j.val, lt_of_lt_of_le j.2 hd⟩, ?_⟩
      ext i
      by_cases h : i.val < d
      · simp [ψ, h]
      · simp [ψ, h, hz i (not_lt.1 h)]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]; simp

theorem finrank_tangent (d : ℕ) (M : Set E) (hM : ProjLikeRetr.Retractor.IsSubmanifold 1 d M)
    (x : E) (hx : x ∈ M) : Module.finrank ℝ (tangentSpace M x) = d := by
  obtain ⟨hd, hxM, φ, hxs, h1, h2, hs⟩ := hM x hx
  let c : Chart E 1 := ⟨φ, le_rfl, h1, h2⟩
  have hs' : M ∩ c.φ.source = {x | x ∈ c.φ.source ∧ ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → c.φ x i = 0} := hs
  have ht := c.tangentSpace_eq hs' hxs hx
  let e : E ≃ₗ[ℝ] FF E :=
    LinearEquiv.ofLinear (c.L x : E →ₗ[ℝ] FF E) (c.R x : FF E →ₗ[ℝ] E)
      (LinearMap.ext fun z => c.L_R hxs z) (LinearMap.ext fun z => c.R_L hxs z)
  have : Module.finrank ℝ ((Sd E d).comap (c.L x : E →ₗ[ℝ] FF E)) = Module.finrank ℝ (Sd E d) := by
    exact (LinearEquiv.ofSubmodule' e (Sd E d)).finrank_eq
  rw [ht, this, finrank_Sd d hd]

end Chart
end ProjLikeRetr.Projective

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma gauss_inner_smul (r : E) : ∫ u, ⟪r, u⟫_ℝ • u ∂(stdGaussian E) = r := by
  have hμ : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  rw [← covarianceOperator_apply hμ]
  refine ext_inner_right ℝ fun y => ?_
  rw [covarianceOperator_inner hμ]
  have h := covarianceBilin_apply hμ r y
  rw [covarianceBilin_stdGaussian] at h
  have h0 : ∫ z, id z ∂(stdGaussian E) = 0 := integral_id_stdGaussian
  simp only [h0, sub_zero] at h
  rw [← h]
  exact (innerSL_apply_apply ℝ r y).symm

lemma gauss_integrable_norm_pow (k : ℕ) : Integrable (fun u : E => ‖u‖ ^ k) (stdGaussian E) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  exact (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow hk.ne'

lemma gauss_integrable_proj_pow (T : Submodule ℝ E) (k : ℕ) :
    Integrable (fun u : E => ‖T.starProjection u‖ ^ k) (stdGaussian E) := by
  refine Integrable.mono' (gauss_integrable_norm_pow k) (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le T u) k

lemma gauss_proj_cube (T : Submodule ℝ E) (hm2 : ∫ u, ‖T.starProjection u‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ T)
    (hm4 : ∫ u, ‖T.starProjection u‖ ^ 4 ∂(stdGaussian E) = (Module.finrank ℝ T : ℝ) ^ 2 + 2 * Module.finrank ℝ T) :
    ∫ u, ‖T.starProjection u‖ ^ 3 ∂(stdGaussian E) ≤ (Module.finrank ℝ T : ℝ) * √((Module.finrank ℝ T : ℝ) + 2) := by
  set d : ℝ := (Module.finrank ℝ T : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set c : ℝ := √(d + 2) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hcc : c * c = d + 2 := Real.mul_self_sqrt (by linarith)
  have hpt : ∀ u : E, ‖T.starProjection u‖ ^ 3 ≤ (c * ‖T.starProjection u‖ ^ 2 + ‖T.starProjection u‖ ^ 4 / c) / 2 := by
    intro u
    set a := ‖T.starProjection u‖
    have : (c * a ^ 2 + a ^ 4 / c) / 2 - a ^ 3 = (a * c - a ^ 2) ^ 2 / (2 * c) := by
      field_simp; ring
    have h2 : 0 ≤ (a * c - a ^ 2) ^ 2 / (2 * c) := by positivity
    linarith
  calc ∫ u, ‖T.starProjection u‖ ^ 3 ∂(stdGaussian E)
      ≤ ∫ u, (c * ‖T.starProjection u‖ ^ 2 + ‖T.starProjection u‖ ^ 4 / c) / 2 ∂(stdGaussian E) :=
        integral_mono (gauss_integrable_proj_pow T 3)
          ((((gauss_integrable_proj_pow T 2).const_mul c).add ((gauss_integrable_proj_pow T 4).div_const c)).div_const 2) hpt
    _ = (c * d + (d ^ 2 + 2 * d) / c) / 2 := by
        rw [integral_div, integral_add ((gauss_integrable_proj_pow T 2).const_mul c) ((gauss_integrable_proj_pow T 4).div_const c),
          integral_const_mul, integral_div, hm2, hm4]
    _ = d * c := by
        field_simp
        nlinarith [hcc]
end

open ProjLikeRetr.Retractor

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : ZORiem.RGD.IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪ZORiem.RGD.rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    Integrable (ZORiem.RGD.zoGrad M R f mu x) (stdGaussian E) ∧
      ‖∫ u₀, ZORiem.RGD.zoGrad M R f mu x u₀ ∂(stdGaussian E) - ZORiem.RGD.rgrad M f x‖ ≤
        mu * L / 2 * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) := by
  classical
  set T := tangentSpace M x with hTdef
  have hT : Module.finrank ℝ T = d := ProjLikeRetr.Projective.finrank_tangent d M hM x hx
  obtain ⟨hm2, hm4⟩ := gauss_proj_moments T
  have hcube := gauss_proj_cube T hm2 hm4
  rw [hT] at hcube
  set r := ZORiem.RGD.rgrad M f x with hr
  have hrT : r ∈ T := Submodule.starProjection_apply_mem _ _
  have hPr : T.starProjection r = r := Submodule.starProjection_eq_self_iff.2 hrT
  obtain ⟨_, _, hcd, _⟩ := hR x hx
  have hRcont : Continuous (fun η : T => R x η) := hcd.continuous
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous (ZORiem.RGD.zoGrad M R f mu x) := by
    unfold ZORiem.RGD.zoGrad ZORiem.RGD.dir
    have hP : Continuous (fun u₀ : E => T.starProjection u₀) := by fun_prop
    have hmem : ∀ u₀ : E, mu • T.starProjection u₀ ∈ T := fun u₀ =>
      T.smul_mem _ (Submodule.starProjection_apply_mem _ _)
    have h1 : Continuous (fun u₀ : E => (⟨mu • T.starProjection u₀, hmem u₀⟩ : T)) :=
      Continuous.subtype_mk (hP.const_smul mu) _
    have h2 : Continuous (fun u₀ : E => R x (mu • T.starProjection u₀)) := hRcont.comp h1
    exact ((hfc.comp h2).sub continuous_const).div_const mu |>.smul hP
  set P : E → E := fun u₀ => T.starProjection u₀ with hP
  let h : E → E := fun u₀ => ⟪r, u₀⟫_ℝ • T.starProjection u₀
  have hhc : Continuous h := by
    have : Continuous (fun u₀ : E => ⟪r, u₀⟫_ℝ) := by fun_prop
    exact this.smul (by fun_prop)
  have hpt : ∀ u₀ : E, ‖ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀‖ ≤ (L * mu / 2) * ‖T.starProjection u₀‖ ^ 3 := by
    intro u₀
    set u := T.starProjection u₀ with hu
    have hum : u ∈ T := Submodule.starProjection_apply_mem _ _
    have hinner : ⟪r, u⟫_ℝ = ⟪r, u₀⟫_ℝ := by
      rw [hu, ← Submodule.inner_starProjection_left_eq_right, hPr]
    have hA := hA21 x hx (mu • u) (T.smul_mem _ hum)
    have e : ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀ =
        ((f (R x (mu • u)) - f x - ⟪r, mu • u⟫_ℝ) / mu) • u := by
      show ((f (R x (mu • T.starProjection u₀)) - f x) / mu) • T.starProjection u₀ - ⟪r, u₀⟫_ℝ • T.starProjection u₀ = _
      rw [← hu, ← hinner, inner_smul_right, ← sub_smul]
      congr 1; field_simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hmu]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmu] at hA
    have h1 : |f (R x (mu • u)) - f x - ⟪r, mu • u⟫_ℝ| / mu ≤ L * mu / 2 * ‖u‖ ^ 2 := by
      rw [div_le_iff₀ hmu]
      calc _ ≤ _ := hA
        _ = _ := by ring
    calc _ ≤ (L * mu / 2 * ‖u‖ ^ 2) * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  have hint_h : Integrable h (stdGaussian E) := by
    refine Integrable.mono' ((gauss_integrable_norm_pow 2).const_mul ‖r‖) hhc.aestronglyMeasurable (ae_of_all _ fun u₀ => ?_)
    simp only [h, norm_smul, Real.norm_eq_abs]
    calc |⟪r, u₀⟫_ℝ| * ‖T.starProjection u₀‖ ≤ (‖r‖ * ‖u₀‖) * ‖u₀‖ :=
          mul_le_mul (abs_real_inner_le_norm _ _) (Submodule.norm_starProjection_apply_le T u₀) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hint_e : Integrable (fun u₀ => ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀) (stdGaussian E) := by
    refine Integrable.mono' ((gauss_integrable_proj_pow T 3).const_mul (L * mu / 2)) (hgc.sub hhc).aestronglyMeasurable (ae_of_all _ hpt)
  have hint_g : Integrable (ZORiem.RGD.zoGrad M R f mu x) (stdGaussian E) := by
    have := hint_e.add hint_h
    have e : ZORiem.RGD.zoGrad M R f mu x =
        (fun u₀ => ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀) + h := by
      funext u₀; simp
    rw [e]; exact this
  have hi : Integrable (fun u : E => ⟪r, u⟫_ℝ • u) (stdGaussian E) := by
    refine Integrable.mono' ((gauss_integrable_norm_pow 2).const_mul ‖r‖) (by fun_prop) (ae_of_all _ fun u => ?_)
    simp only [norm_smul, Real.norm_eq_abs]
    calc |⟪r, u⟫_ℝ| * ‖u‖ ≤ (‖r‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring
  have hint_val : ∫ u₀, h u₀ ∂(stdGaussian E) = r := by
    have : ∀ u₀ : E, h u₀ = T.starProjection (⟪r, u₀⟫_ℝ • u₀) := fun u₀ => by simp [h]
    simp_rw [this]
    rw [ContinuousLinearMap.integral_comp_comm (T.starProjection : E →L[ℝ] E) hi, gauss_inner_smul, hPr]
  refine ⟨hint_g, ?_⟩
  have e2 : ∫ u₀, ZORiem.RGD.zoGrad M R f mu x u₀ ∂(stdGaussian E) - r =
      ∫ u₀, (ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀) ∂(stdGaussian E) := by
    rw [integral_sub hint_g hint_h, hint_val]
  rw [e2]
  have hC : 0 ≤ L * mu / 2 := by positivity
  calc ‖∫ u₀, (ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀) ∂(stdGaussian E)‖
      ≤ ∫ u₀, ‖ZORiem.RGD.zoGrad M R f mu x u₀ - h u₀‖ ∂(stdGaussian E) := norm_integral_le_integral_norm _
    _ ≤ ∫ u₀, (L * mu / 2) * ‖T.starProjection u₀‖ ^ 3 ∂(stdGaussian E) :=
        integral_mono hint_e.norm ((gauss_integrable_proj_pow T 3).const_mul _) hpt
    _ = (L * mu / 2) * ∫ u₀, ‖T.starProjection u₀‖ ^ 3 ∂(stdGaussian E) := integral_const_mul _ _
    _ ≤ (L * mu / 2) * ((d : ℝ) * √((d : ℝ) + 2)) := mul_le_mul_of_nonneg_left hcube hC
    _ ≤ mu * L / 2 * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        have hr3 : ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) = ((d : ℝ) + 3) * √((d : ℝ) + 3) := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        rw [hr3]
        have h1 : (d : ℝ) * √((d : ℝ) + 2) ≤ ((d : ℝ) + 3) * √((d : ℝ) + 3) :=
          mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by positivity)
        calc (L * mu / 2) * ((d : ℝ) * √((d : ℝ) + 2)) ≤ (L * mu / 2) * (((d : ℝ) + 3) * √((d : ℝ) + 3)) :=
              mul_le_mul_of_nonneg_left h1 hC
          _ = _ := by ring
