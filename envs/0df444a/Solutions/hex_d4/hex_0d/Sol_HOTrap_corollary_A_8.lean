-- Prove2me | solution 1 for HOTrap.corollary_A_8
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T09:28:56.182423+00:00
-- url     : https://prove2.me/submissions/91271f13-9bd9-4e4f-a242-d517eefd27ea

import Mathlib
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_40.hex_db.Def_HOTrap_PolyLE
import Definitions.hex_08.hex_74.Def_HOTrap_IsUnisolvent
import Definitions.hex_e9.hex_30.Def_HOTrap_IsLagrangeBasis
import Definitions.hex_a2.hex_07.Def_HOTrap_interpolant
import Definitions.hex_c7.hex_34.Def_HOTrap_lineIntegralModel
import Definitions.hex_b4.hex_83.Def_HOTrap_GradModelBounds
import Theorems.hex_61.hex_f3.Thm_HOTrap_lemma_A_3
import Theorems.hex_a6.hex_8f.Thm_HOTrap_proposition_A_5
import Theorems.hex_57.hex_4e.Thm_HOTrap_lemma_A_7

/-!
# Corollary A.8 (reconstruction from gradient data)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Corollary A.8.

For `p ≥ 2` the nodes and the Lagrange basis are those of Proposition A.5 at degree `p − 1`. The
gradient `∇f` is of class `C^{p−1,β}(L)`, so the interpolant `W` of the supplied gradients
approximates `∇f` and `DW` approximates `D(∇f)`. Lemma A.7 at `x = c` turns these into bounds for
the line-integral model. For `p = 1` the node set is `{c}`, the model is `⟨g̃_c, y − c⟩`, and the
bounds follow from the first-order Taylor remainder (Lemma A.3) and Hölder continuity of `∇f`.
The increment bounds follow from the value and gradient bounds by the mean value inequality on
the convex set `S`.
-/

namespace HOTrap.GradRecon

open Set Filter Topology

variable {d : ℕ}

/-! ### Polynomial functions -/

/-- Polynomial functions on `ℝ^d` are smooth. -/
theorem contDiff_polyEval (n : WithTop ℕ∞) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEval d P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval d (MvPolynomial.C a) = fun _ => a := by
      funext y
      simp [polyEval]
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval d (p * MvPolynomial.X i) =
        fun y => polyEval d p y * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
      funext y
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

theorem contDiff_of_mem_polyLE (n : WithTop ℕ∞) {q : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ PolyLE d q) : ContDiff ℝ n φ := by
  obtain ⟨P, -, rfl⟩ := Submodule.mem_map.mp hφ
  exact contDiff_polyEval n P

/-- A vector field with polynomial components is smooth. -/
theorem contDiff_field (n : WithTop ℕ∞) {q : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ i, (fun y => W y i) ∈ PolyLE d q) : ContDiff ℝ n W :=
  contDiff_euclidean.mpr fun i => contDiff_of_mem_polyLE n (hW i)

theorem const_mem_polyLE (a : ℝ) (q : ℕ) :
    (fun _ : EuclideanSpace ℝ (Fin d) => a) ∈ PolyLE d q := by
  refine Submodule.mem_map.mpr ⟨MvPolynomial.C a, ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
    exact Nat.zero_le q
  · funext y
    simp [polyEval]

/-- The elements of `Π^d_0` are the constants. -/
theorem polyLE_zero_const {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ PolyLE d 0) :
    ∃ a : ℝ, φ = fun _ => a := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.mp hφ
  rw [MvPolynomial.mem_restrictTotalDegree] at hQ
  have hQ0 : Q = MvPolynomial.C (Q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hQ)
  refine ⟨Q.coeff 0, ?_⟩
  funext y
  rw [hQ0]
  simp [polyEval]

/-! ### The Riesz map and the gradient -/

/-- The Riesz map `(ℝ^d)* → ℝ^d` as a real-linear continuous map. -/
noncomputable def riesz (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm φ
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }
    1 (fun φ => by simp)

theorem norm_riesz_le : ‖riesz d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem gradient_eq_riesz (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradient f = fun w => riesz d (fderiv ℝ f w) :=
  rfl

/-- Pairing with the gradient is the derivative. -/
theorem inner_gradient (g : EuclideanSpace ℝ (Fin d) → ℝ) (y h : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient g y) h = fderiv ℝ g y h := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem norm_gradient_sub (P f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient P z - gradient f z‖ = ‖fderiv ℝ P z - fderiv ℝ f z‖ := by
  unfold gradient
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- If `f ∈ C^{q+1,β}(L)` near `S`, then `∇f ∈ C^{q,β}(L)` near `S`. -/
theorem holderNear_gradient (q : ℕ) (β L : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : HolderNear S (q + 1) β L f) :
    HolderNear S q β L (gradient f) := by
  obtain ⟨U, hSU, hU, hC, hH⟩ := hf
  have hD : ContDiffOn ℝ q (fderiv ℝ f) U := hC.fderiv_of_isOpen hU (by norm_cast)
  refine ⟨U, hSU, hU, ?_, fun x hx y hy => ?_⟩
  · exact (riesz d).contDiff.comp_contDiffOn hD
  · have hx' : iteratedFDeriv ℝ q (gradient f) x =
        (riesz d).compContinuousMultilinearMap (iteratedFDeriv ℝ q (fderiv ℝ f) x) :=
      (riesz d).iteratedFDeriv_comp_left (hD.contDiffAt (hU.mem_nhds hx)) le_rfl
    have hy' : iteratedFDeriv ℝ q (gradient f) y =
        (riesz d).compContinuousMultilinearMap (iteratedFDeriv ℝ q (fderiv ℝ f) y) :=
      (riesz d).iteratedFDeriv_comp_left (hD.contDiffAt (hU.mem_nhds hy)) le_rfl
    have hsub : (riesz d).compContinuousMultilinearMap (iteratedFDeriv ℝ q (fderiv ℝ f) x) -
        (riesz d).compContinuousMultilinearMap (iteratedFDeriv ℝ q (fderiv ℝ f) y) =
        (riesz d).compContinuousMultilinearMap
          (iteratedFDeriv ℝ q (fderiv ℝ f) x - iteratedFDeriv ℝ q (fderiv ℝ f) y) := by
      ext m
      simp
    have key : ‖iteratedFDeriv ℝ q (fderiv ℝ f) x - iteratedFDeriv ℝ q (fderiv ℝ f) y‖ =
        ‖iteratedFDeriv ℝ (q + 1) f x - iteratedFDeriv ℝ (q + 1) f y‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    rw [hx', hy', hsub]
    calc ‖(riesz d).compContinuousMultilinearMap
          (iteratedFDeriv ℝ q (fderiv ℝ f) x - iteratedFDeriv ℝ q (fderiv ℝ f) y)‖
        ≤ ‖riesz d‖ * ‖iteratedFDeriv ℝ q (fderiv ℝ f) x - iteratedFDeriv ℝ q (fderiv ℝ f) y‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ q (fderiv ℝ f) x - iteratedFDeriv ℝ q (fderiv ℝ f) y‖ :=
          mul_le_mul_of_nonneg_right norm_riesz_le (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (q + 1) f x - iteratedFDeriv ℝ (q + 1) f y‖ := by rw [one_mul, key]
      _ ≤ L * ‖x - y‖ ^ β := hH x hx y hy

/-! ### Interpolation of vector data -/

/-- The components of the interpolant of vector data lie in the interpolation space. -/
theorem interpolant_coord_mem {ι : Type*} [Fintype ι]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {z : ι → EuclideanSpace ℝ (Fin d)}
    {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    (v : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fun y => interpolant ℓ v y i) ∈ Q := by
  have h : (fun y => interpolant ℓ v y i) = ∑ k, v k i • ℓ k := by
    funext y
    simp [interpolant, Finset.sum_apply, mul_comm]
  rw [h]
  exact Q.sum_mem fun k _ => Q.smul_mem _ (hℓ.1 k)

/-- The interpolant takes the supplied value at each node. -/
theorem interpolant_node {ι : Type*} [Fintype ι] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : ι → EuclideanSpace ℝ (Fin d)} {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : IsLagrangeBasis Q z ℓ) (v : ι → G) (k : ι) : interpolant ℓ v (z k) = v k := by
  show ∑ i, ℓ i (z k) • v i = v k
  rw [Finset.sum_eq_single k]
  · rw [hℓ.2.1 k, one_smul]
  · intro i _ hik
    rw [hℓ.2.2 i k hik, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The stability sums of a polynomial Lagrange basis are bounded on a compact set. -/
theorem exists_stability_bounds {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : IsCompact S)
    {ι : Type*} [Fintype ι] {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ x, ℓ x ∈ PolyLE d q) :
    ∃ Λ₀ Λ₁ : ℝ, (∀ y ∈ S, ∑ x, |ℓ x y| ≤ Λ₀) ∧ (∀ y ∈ S, ∑ x, ‖gradient (ℓ x) y‖ ≤ Λ₁) := by
  have h0 : Continuous fun y => ∑ x, |ℓ x y| :=
    continuous_finsetSum _ fun x _ => ((contDiff_of_mem_polyLE 0 (hℓ x)).continuous).abs
  have h1 : Continuous fun y => ∑ x, ‖gradient (ℓ x) y‖ := by
    refine continuous_finsetSum _ fun x _ => Continuous.norm ?_
    exact (riesz d).continuous.comp
      ((contDiff_of_mem_polyLE 1 (hℓ x)).continuous_fderiv one_ne_zero)
  obtain ⟨Λ₀, hΛ₀⟩ := hSc.exists_bound_of_continuousOn h0.continuousOn
  obtain ⟨Λ₁, hΛ₁⟩ := hSc.exists_bound_of_continuousOn h1.continuousOn
  exact ⟨Λ₀, Λ₁, fun y hy => (Real.le_norm_self _).trans (hΛ₀ y hy),
    fun y hy => (Real.le_norm_self _).trans (hΛ₁ y hy)⟩

/-! ### From sup-norm bounds to `GradModelBounds` -/

/-- A value bound and a gradient bound on the convex set `S`, together with `P(c) = 0`, give the
increment bounds (69). -/
theorem gradModelBounds_of {S : Set (EuclideanSpace ℝ (Fin d))} (hSv : Convex ℝ S)
    {c : EuclideanSpace ℝ (Fin d)} (hcS : c ∈ S) {f P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : CkNear S 1 f) (hP : Differentiable ℝ P) (hPc : P c = 0) {B₀ B₁ : ℝ}
    (h0 : ∀ y ∈ S, |P y - f y + f c| ≤ B₀)
    (h1 : ∀ y ∈ S, ‖gradient P y - gradient f y‖ ≤ B₁) :
    GradModelBounds S c f P B₀ B₁ := by
  obtain ⟨U, hUo, hSU, hfU⟩ := hf
  have hfU' : ContDiffOn ℝ 1 f U := by exact_mod_cast hfU
  have hfd : ∀ z ∈ S, DifferentiableAt ℝ f z := fun z hz =>
    (hfU'.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hSU hz))
  have hinc : ∀ x ∈ S, ∀ y ∈ S, |P y - P x - f y + f x| ≤ B₁ * ‖y - x‖ := by
    intro x hx y hy
    have hd : ∀ z ∈ S, DifferentiableAt ℝ (fun w => P w - f w) z := fun z hz =>
      (hP z).sub (hfd z hz)
    have hb : ∀ z ∈ S, ‖fderiv ℝ (fun w => P w - f w) z‖ ≤ B₁ := by
      intro z hz
      rw [fderiv_fun_sub (hP z) (hfd z hz), ← norm_gradient_sub]
      exact h1 z hz
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hb hSv hx hy
    rw [Real.norm_eq_abs] at h
    have e : P y - P x - f y + f x = (P y - f y) - (P x - f x) := by ring
    rw [e]
    exact h
  refine ⟨h0, h1, fun x hx y hy => le_min ?_ (hinc x hx y hy), fun y hy => le_min ?_ ?_⟩
  · have e : P y - P x - f y + f x = (P y - f y + f c) - (P x - f x + f c) := by ring
    rw [e]
    calc |(P y - f y + f c) - (P x - f x + f c)|
        ≤ |P y - f y + f c| + |P x - f x + f c| := abs_sub _ _
      _ ≤ B₀ + B₀ := add_le_add (h0 y hy) (h0 x hx)
      _ = 2 * B₀ := by ring
  · rw [hPc, sub_zero]
    exact h0 y hy
  · exact hinc c hcS y hy

/-! ### The three structural conclusions -/

theorem basic {p : ℕ} (hp : 1 ≤ p) {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : IsCompact S)
    (hSv : Convex ℝ S) {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ interior S) {ρ : ℝ}
    (hρ : IsGreatest ((fun y => ‖y - c‖) '' S) ρ) {X : Finset (EuclideanSpace ℝ (Fin d))}
    {ℓ : X → EuclideanSpace ℝ (Fin d) → ℝ} (hcX : c ∈ X)
    (hℓ : IsLagrangeBasis (PolyLE d (p - 1)) (Subtype.val : X → EuclideanSpace ℝ (Fin d)) ℓ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : CkNear S 1 f)
    (gt : X → EuclideanSpace ℝ (Fin d)) :
    lineIntegralModel (interpolant ℓ gt) c ∈ PolyLE d p ∧
      lineIntegralModel (interpolant ℓ gt) c c = 0 ∧
      gradient (lineIntegralModel (interpolant ℓ gt) c) c = gt ⟨c, hcX⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := HOTrap.lemma_A_7 hp S hSc hSv ⟨c, hc⟩ c (interior_subset hc) ρ hρ f hf
    (interpolant ℓ gt) (fun i => interpolant_coord_mem hℓ gt i)
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  exact interpolant_node hℓ gt ⟨c, hcX⟩

theorem ckNear_of_holderNear {p k : ℕ} (hk : k ≤ p) {β L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderNear S p β L f) : CkNear S k f := by
  obtain ⟨U, hSU, hUo, hfU, -⟩ := hf
  exact ⟨U, hUo, hSU, hfU.of_le (by exact_mod_cast hk)⟩

theorem taylorConst_nonneg (j : ℕ) {β : ℝ} (hβ : 0 < β) : 0 ≤ taylorConst j β := by
  unfold taylorConst
  exact Finset.prod_nonneg fun i _ => by positivity

end HOTrap.GradRecon

namespace HOTrap.GradRecon

open Set Filter Topology

variable {d : ℕ}

/-! ### Degree `p ≥ 2` -/

/-- The bounds of Lemma A.7 at `x = c`, fed with the interpolation errors of degree `p − 1`.
`A₀` and `A₁` stand for the data errors `Λ₀ τ` and `Λ₁ τ`. -/
theorem model_bounds_ge_two {p : ℕ} (hp2 : 2 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : IsCompact S) (hSv : Convex ℝ S)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ interior S) {ρ : ℝ}
    (hρ : IsGreatest ((fun y => ‖y - c‖) '' S) ρ) {ν : ℝ} (hν : ν = (p : ℝ) + β)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {L : ℝ} (hL : 0 ≤ L) (hf : HolderNear S p β L f)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hW : ∀ i, (fun y => W y i) ∈ PolyLE d (p - 1)) {A₀ A₁ : ℝ}
    (h0 : ∀ y ∈ S, ‖W y - gradient f y‖ ≤
      3 / 2 * taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) + A₀)
    (h1 : ∀ y ∈ S, ‖fderiv ℝ (fun w => W w - gradient f w) y‖ ≤
      3 / 2 * taylorConst (p - 1 - 1) β * L * ρ ^ (((p - 1 - 1 : ℕ) : ℝ) + β) + A₁) :
    (∀ y ∈ S, |lineIntegralModel W c y - f y + f c| ≤
      2 * taylorConst (p - 1) β * L * ρ ^ ν + ρ * A₀) ∧
    (∀ y ∈ S, ‖gradient (lineIntegralModel W c) y - gradient f y‖ ≤
      (2 * taylorConst (p - 1) β + taylorConst (p - 2) β) * L * ρ ^ (ν - 1) +
        (A₀ + ρ / 2 * A₁)) := by
  have hcS : c ∈ S := interior_subset hc
  have hρle : ∀ y ∈ S, ‖y - c‖ ≤ ρ := fun y hy => hρ.2 ⟨y, hy, rfl⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρle c hcS)
  have hf1 : CkNear S 1 f := ckNear_of_holderNear (by omega) hf
  have hf2 : CkNear S 2 f := ckNear_of_holderNear hp2 hf
  obtain ⟨U, hSU, hUo, hfU, -⟩ := hf
  have hfU2 : ContDiffOn ℝ 2 f U := hfU.of_le (by exact_mod_cast hp2)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U := hfU2.fderiv_of_isOpen hUo (by norm_num)
  have hWd : Differentiable ℝ W := (contDiff_field 1 hW).differentiable one_ne_zero
  have hgd : ∀ y ∈ S, DifferentiableAt ℝ (gradient f) y := by
    intro y hy
    have h : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hD.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hSU hy))
    exact (riesz d).differentiableAt.comp y h
  obtain ⟨-, -, -, hA7⟩ :=
    HOTrap.lemma_A_7 (by omega : 1 ≤ p) S hSc hSv ⟨c, hc⟩ c hcS ρ hρ f hf1 W hW
  obtain ⟨hval, hgrad⟩ := hA7 _ h0
  have h1' : ∀ y ∈ S, ‖fderiv ℝ W y - fderiv ℝ (gradient f) y‖ ≤
      3 / 2 * taylorConst (p - 1 - 1) β * L * ρ ^ (((p - 1 - 1 : ℕ) : ℝ) + β) + A₁ := by
    intro y hy
    rw [← fderiv_fun_sub (hWd y) (hgd y hy)]
    exact h1 y hy
  have hgrad' := hgrad hf2 _ h1'
  -- powers of `ρ`
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hc1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((p - 1 - 1 : ℕ) : ℝ) = (p : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hpow0 : ρ * ρ ^ (((p - 1 : ℕ) : ℝ) + β) = ρ ^ ν := by
    have e : ν = (((p - 1 : ℕ) : ℝ) + β) + 1 := by
      rw [hν, hc1]
      ring
    have h := Real.rpow_add' hρ0 (y := ((p - 1 : ℕ) : ℝ) + β) (z := 1) (by rw [hc1]; linarith)
    rw [Real.rpow_one] at h
    rw [e, h, mul_comm]
  have hpow1 : ρ * ρ ^ (((p - 1 - 1 : ℕ) : ℝ) + β) = ρ ^ (ν - 1) := by
    have e : ν - 1 = (((p - 1 - 1 : ℕ) : ℝ) + β) + 1 := by
      rw [hν, hc2]
      ring
    have h := Real.rpow_add' hρ0 (y := ((p - 1 - 1 : ℕ) : ℝ) + β) (z := 1)
      (by rw [hc2]; linarith)
    rw [Real.rpow_one] at h
    rw [e, h, mul_comm]
  have hpow2 : ρ ^ (((p - 1 : ℕ) : ℝ) + β) = ρ ^ (ν - 1) := by
    congr 1
    rw [hν, hc1]
    ring
  have ha : 0 ≤ taylorConst (p - 1) β := taylorConst_nonneg _ hβ0
  have ha' : 0 ≤ taylorConst (p - 1 - 1) β := taylorConst_nonneg _ hβ0
  have hsub : p - 2 = p - 1 - 1 := by omega
  constructor
  · intro y hy
    have h := hval y hy
    have hT : 0 ≤ taylorConst (p - 1) β * L * ρ ^ ν :=
      mul_nonneg (mul_nonneg ha hL) (Real.rpow_nonneg hρ0 _)
    have e : ρ * (3 / 2 * taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) + A₀) =
        3 / 2 * (taylorConst (p - 1) β * L * ρ ^ ν) + ρ * A₀ := by
      rw [← hpow0]
      ring
    rw [e] at h
    linarith
  · intro y hy
    have h := hgrad' y hy
    have hR : 0 ≤ ρ ^ (ν - 1) := Real.rpow_nonneg hρ0 _
    have hT : 0 ≤ taylorConst (p - 1) β * L * ρ ^ (ν - 1) := mul_nonneg (mul_nonneg ha hL) hR
    have hT' : 0 ≤ taylorConst (p - 1 - 1) β * L * ρ ^ (ν - 1) :=
      mul_nonneg (mul_nonneg ha' hL) hR
    have e : 3 / 2 * taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) + A₀ +
        1 / 2 * ρ *
          (3 / 2 * taylorConst (p - 1 - 1) β * L * ρ ^ (((p - 1 - 1 : ℕ) : ℝ) + β) + A₁) =
        3 / 2 * (taylorConst (p - 1) β * L * ρ ^ (ν - 1)) +
          3 / 4 * (taylorConst (p - 1 - 1) β * L * ρ ^ (ν - 1)) + (A₀ + ρ / 2 * A₁) := by
      rw [hpow2, ← hpow1]
      ring
    rw [e] at h
    rw [hsub]
    linarith

/-! ### Degree `p = 1` -/

theorem deg0_lagrange (c : EuclideanSpace ℝ (Fin d)) :
    IsLagrangeBasis (PolyLE d 0)
      (Subtype.val : ({c} : Finset (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
      (fun _ _ => (1 : ℝ)) := by
  refine ⟨fun _ => const_mem_polyLE 1 0, fun _ => rfl, fun i k hik => ?_⟩
  exact absurd (Subtype.ext
    ((Finset.mem_singleton.mp i.2).trans (Finset.mem_singleton.mp k.2).symm)) hik

theorem deg0_unisolvent (c : EuclideanSpace ℝ (Fin d)) :
    IsUnisolvent (PolyLE d 0)
      (Subtype.val : ({c} : Finset (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)) := by
  constructor
  · intro q₁ q₂ h
    obtain ⟨a₁, h₁⟩ := polyLE_zero_const q₁.2
    obtain ⟨a₂, h₂⟩ := polyLE_zero_const q₂.2
    have e₁ : (q₁ : EuclideanSpace ℝ (Fin d) → ℝ) c = a₁ := by rw [h₁]
    have e₂ : (q₂ : EuclideanSpace ℝ (Fin d) → ℝ) c = a₂ := by rw [h₂]
    have hc' : a₁ = a₂ := by
      rw [← e₁, ← e₂]
      exact congrFun h ⟨c, Finset.mem_singleton_self c⟩
    apply Subtype.ext
    rw [h₁, h₂, hc']
  · intro v
    refine ⟨⟨fun _ => v ⟨c, Finset.mem_singleton_self c⟩, const_mem_polyLE _ 0⟩, ?_⟩
    funext i
    have hi : i = ⟨c, Finset.mem_singleton_self c⟩ :=
      Subtype.ext (Finset.mem_singleton.mp i.2)
    rw [hi]

/-- For a constant field the model is linear: `P(y) = ⟨g, y − c⟩`. -/
theorem lineIntegralModel_const (g c y : EuclideanSpace ℝ (Fin d)) :
    lineIntegralModel (fun _ => g) c y = inner ℝ g (y - c) := by
  unfold lineIntegralModel
  rw [intervalIntegral.integral_const]
  simp

theorem gradient_linear (g c y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ g (y - c)) y = g := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ g (y - c))
      (innerSL ℝ g) y := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ g (y - c)) =
        fun y => innerSL ℝ g y - inner ℝ g c := by
      funext y
      rw [inner_sub_right]
      rfl
    rw [h1]
    exact (innerSL ℝ g).hasFDerivAt.sub_const _
  refine ext_inner_right ℝ fun h' => ?_
  rw [inner_gradient, h.fderiv]
  rfl

theorem taylorPoly_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (c y : EuclideanSpace ℝ (Fin d)) :
    taylorPoly f 1 c y = f c + fderiv ℝ f c (y - c) := by
  simp [taylorPoly, Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]

/-- The bounds for `p = 1`, where the model is `P(y) = ⟨g, y − c⟩`. -/
theorem model_bounds_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : IsCompact S) (hSv : Convex ℝ S)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ interior S) {ρ : ℝ}
    (hρ : IsGreatest ((fun y => ‖y - c‖) '' S) ρ) (f : EuclideanSpace ℝ (Fin d) → ℝ) {L τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hf : HolderNear S 1 β L f) (g : EuclideanSpace ℝ (Fin d))
    (hg : ‖g - gradient f c‖ ≤ τ) :
    (∀ y ∈ S, |lineIntegralModel (fun _ => g) c y - f y + f c| ≤
      taylorConst 1 β * L * ρ ^ (1 + β) + ρ * τ) ∧
    (∀ y ∈ S, ‖gradient (lineIntegralModel (fun _ => g) c) y - gradient f y‖ ≤
      L * ρ ^ β + τ) := by
  have hcS : c ∈ S := interior_subset hc
  have hρle : ∀ y ∈ S, ‖y - c‖ ≤ ρ := fun y hy => hρ.2 ⟨y, hy, rfl⟩
  have hmodel : lineIntegralModel (fun _ => g) c = fun y => inner ℝ g (y - c) :=
    funext fun y => lineIntegralModel_const g c y
  constructor
  · intro y hy
    have h := HOTrap.lemma_A_3 1 β L hβ0 hβ1 hL S hSv f hf c hcS 0 (Nat.zero_le 1) (y - c)
      (by simpa using hy)
    rw [norm_iteratedFDeriv_zero] at h
    simp only [add_sub_cancel, Nat.sub_zero, Nat.cast_one] at h
    rw [taylorPoly_one, Real.norm_eq_abs] at h
    rw [lineIntegralModel_const]
    have e : inner ℝ g (y - c) - f y + f c =
        inner ℝ (g - gradient f c) (y - c) - (f y - (f c + fderiv ℝ f c (y - c))) := by
      rw [inner_sub_left, inner_gradient]
      ring
    rw [e]
    have b1 : |inner ℝ (g - gradient f c) (y - c)| ≤ τ * ρ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hg (hρle y hy) (norm_nonneg _) hτ)
    have b2 : taylorConst 1 β * L * ‖y - c‖ ^ (1 + β) ≤ taylorConst 1 β * L * ρ ^ (1 + β) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hρle y hy) (by linarith))
        (mul_nonneg (taylorConst_nonneg 1 hβ0) hL)
    calc |inner ℝ (g - gradient f c) (y - c) - (f y - (f c + fderiv ℝ f c (y - c)))|
        ≤ |inner ℝ (g - gradient f c) (y - c)| + |f y - (f c + fderiv ℝ f c (y - c))| :=
          abs_sub _ _
      _ ≤ τ * ρ + taylorConst 1 β * L * ρ ^ (1 + β) := add_le_add b1 (h.trans b2)
      _ = taylorConst 1 β * L * ρ ^ (1 + β) + ρ * τ := by ring
  · intro y hy
    rw [hmodel, gradient_linear]
    exact (HOTrap.proposition_A_5.{0} (p := 1) le_rfl β hβ0 hβ1 S hSc hSv c hc ρ hρ).2.2
      (EuclideanSpace ℝ (Fin d)) (gradient f) g L τ hL hτ (holderNear_gradient 0 β L S f hf)
      hg y hy

end HOTrap.GradRecon

open HOTrap HOTrap.GradRecon

theorem solution {d p : ℕ} (hp : 1 ≤ p) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hSc : IsCompact S) (hSv : Convex ℝ S) (c : EuclideanSpace ℝ (Fin d)) (hc : c ∈ interior S)
    (ρ : ℝ) (hρ : IsGreatest ((fun y => ‖y - c‖) '' S) ρ) (ν : ℝ) (hν : ν = (p : ℝ) + β) :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin d))) (ℓ : X → EuclideanSpace ℝ (Fin d) → ℝ) (hcX : c ∈ X),
      ↑X ⊆ S ∧ X.card = (d + p - 1).choose (p - 1) ∧
      IsUnisolvent (PolyLE d (p - 1)) (Subtype.val : X → EuclideanSpace ℝ (Fin d)) ∧
      IsLagrangeBasis (PolyLE d (p - 1)) (Subtype.val : X → EuclideanSpace ℝ (Fin d)) ℓ ∧
      (p = 1 → (∀ x y, ℓ x y = 1) ∧
        ∀ y, ∑ x, |ℓ x y| = 1 ∧ ∑ x, ‖gradient (ℓ x) y‖ = 0) ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (L τ : ℝ) (gt : X → EuclideanSpace ℝ (Fin d)), 0 ≤ L → 0 ≤ τ → HolderNear S p β L f →
        (∀ x : X, ‖gt x - gradient f x‖ ≤ τ) →
        lineIntegralModel (interpolant ℓ gt) c ∈ PolyLE d p ∧
        lineIntegralModel (interpolant ℓ gt) c c = 0 ∧
        gradient (lineIntegralModel (interpolant ℓ gt) c) c = gt ⟨c, hcX⟩ ∧
        (2 ≤ p → ∀ Λ₀ Λ₁ : ℝ, (∀ y ∈ S, ∑ x, |ℓ x y| ≤ Λ₀) →
          (∀ y ∈ S, ∑ x, ‖gradient (ℓ x) y‖ ≤ Λ₁) →
          GradModelBounds S c f (lineIntegralModel (interpolant ℓ gt) c)
            (2 * taylorConst (p - 1) β * L * ρ ^ ν + ρ * Λ₀ * τ)
            ((2 * taylorConst (p - 1) β + taylorConst (p - 2) β) * L * ρ ^ (ν - 1) +
              (Λ₀ + ρ / 2 * Λ₁) * τ)) ∧
        (p = 1 → GradModelBounds S c f (lineIntegralModel (interpolant ℓ gt) c)
          (taylorConst 1 β * L * ρ ^ (1 + β) + ρ * τ) (L * ρ ^ β + τ)) ∧
        (L = 0 → τ = 0 → ∀ y ∈ S, lineIntegralModel (interpolant ℓ gt) c y = f y - f c) := by
  have hcS : c ∈ S := interior_subset hc
  obtain rfl | hp2 : p = 1 ∨ 2 ≤ p := by omega
  · -- degree `p = 1`: the single node `c` with the constant basis function
    have hcX : c ∈ ({c} : Finset (EuclideanSpace ℝ (Fin d))) := Finset.mem_singleton_self c
    refine ⟨{c}, fun _ _ => 1, hcX, ?_, ?_, deg0_unisolvent c, deg0_lagrange c, ?_, ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact hcS
    · simp
    · intro _
      refine ⟨fun _ _ => rfl, fun y => ⟨?_, ?_⟩⟩
      · simp
      · refine Finset.sum_eq_zero fun x _ => ?_
        show ‖gradient (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) y‖ = 0
        rw [gradient_fun_const, norm_zero]
    · intro f L τ gt hL hτ hf hgt
      have hf1 : CkNear S 1 f := ckNear_of_holderNear le_rfl hf
      obtain ⟨b1, b2, b3⟩ := basic le_rfl hSc hSv hc hρ hcX (deg0_lagrange c) f hf1 gt
      have hW : interpolant (fun (_ : ({c} : Finset (EuclideanSpace ℝ (Fin d))))
          (_ : EuclideanSpace ℝ (Fin d)) => (1 : ℝ)) gt = fun _ => gt ⟨c, hcX⟩ := by
        funext y
        show ∑ x, (1 : ℝ) • gt x = gt ⟨c, hcX⟩
        rw [Fintype.sum_eq_single ⟨c, hcX⟩
          (fun x hx => absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx), one_smul]
      obtain ⟨m0, m1⟩ := model_bounds_one hβ0 hβ1 hSc hSv hc hρ f hL hτ hf (gt ⟨c, hcX⟩)
        (hgt ⟨c, hcX⟩)
      rw [← hW] at m0 m1
      refine ⟨b1, b2, b3, fun h => absurd h (by norm_num), fun _ => ?_, fun hL0 hτ0 y hy => ?_⟩
      · exact gradModelBounds_of hSv hcS hf1
          ((contDiff_of_mem_polyLE 1 b1).differentiable one_ne_zero) b2 m0 m1
      · have h := m0 y hy
        simp only [hL0, hτ0, mul_zero, zero_mul, add_zero] at h
        have h' := abs_nonpos_iff.mp h
        linarith
  · -- degree `p ≥ 2`: Proposition A.5 at degree `p − 1`, applied to `∇f`
    obtain ⟨X, ℓ, hXS, hcard, huni, hℓ, hcX, hrec⟩ :=
      (HOTrap.proposition_A_5.{0} (p := p - 1) (by omega) β hβ0 hβ1 S hSc hSv c hc ρ hρ).1
    refine ⟨X, ℓ, hcX, hXS, ?_, huni, hℓ, fun h => absurd h (by omega), ?_⟩
    · rw [hcard]
      congr 1
      omega
    · intro f L τ gt hL hτ hf hgt
      have hf1 : CkNear S 1 f := ckNear_of_holderNear hp hf
      obtain ⟨b1, b2, b3⟩ := basic hp hSc hSv hc hρ hcX hℓ f hf1 gt
      have hgH : HolderNear S (p - 1) β L (gradient f) := by
        have hf' : HolderNear S ((p - 1) + 1) β L f := by rwa [Nat.sub_add_cancel hp]
        exact holderNear_gradient (p - 1) β L S f hf'
      have key : ∀ Λ₀ Λ₁ : ℝ, (∀ y ∈ S, ∑ x, |ℓ x y| ≤ Λ₀) →
          (∀ y ∈ S, ∑ x, ‖gradient (ℓ x) y‖ ≤ Λ₁) →
          (∀ y ∈ S, |lineIntegralModel (interpolant ℓ gt) c y - f y + f c| ≤
            2 * taylorConst (p - 1) β * L * ρ ^ ν + ρ * Λ₀ * τ) ∧
          (∀ y ∈ S, ‖gradient (lineIntegralModel (interpolant ℓ gt) c) y - gradient f y‖ ≤
            (2 * taylorConst (p - 1) β + taylorConst (p - 2) β) * L * ρ ^ (ν - 1) +
              (Λ₀ + ρ / 2 * Λ₁) * τ) := by
        intro Λ₀ Λ₁ hΛ₀ hΛ₁
        obtain ⟨-, -, r0, r1⟩ := hrec (EuclideanSpace ℝ (Fin d)) (gradient f) gt L τ Λ₀ Λ₁ hL hτ
          hgH hgt hΛ₀ hΛ₁
        obtain ⟨m0, m1⟩ := model_bounds_ge_two hp2 hβ0 hSc hSv hc hρ hν f hL hf
          (interpolant ℓ gt) (fun i => interpolant_coord_mem hℓ gt i) r0 r1
        exact ⟨fun y hy => (m0 y hy).trans (le_of_eq (by ring)),
          fun y hy => (m1 y hy).trans (le_of_eq (by ring))⟩
      refine ⟨b1, b2, b3, fun _ Λ₀ Λ₁ hΛ₀ hΛ₁ => ?_, fun h => absurd h (by omega),
        fun hL0 hτ0 y hy => ?_⟩
      · obtain ⟨m0, m1⟩ := key Λ₀ Λ₁ hΛ₀ hΛ₁
        exact gradModelBounds_of hSv hcS hf1
          ((contDiff_of_mem_polyLE 1 b1).differentiable one_ne_zero) b2 m0 m1
      · obtain ⟨Λ₀, Λ₁, hΛ₀, hΛ₁⟩ := exists_stability_bounds hSc hℓ.1
        have h := (key Λ₀ Λ₁ hΛ₀ hΛ₁).1 y hy
        simp only [hL0, hτ0, mul_zero, zero_mul, add_zero] at h
        have h' := abs_nonpos_iff.mp h
        linarith
