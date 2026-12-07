-- Prove2me | solution 1 for WeakCosmicCensorship.trace_derivative3_symm
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T08:57:11.507309+00:00
-- url     : https://prove2.me/submissions/b4a19d37-73ed-4b6f-85c2-6987c7aba047

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set
open StrongCosmicCensorship
open WeakCosmicCensorship
open scoped Matrix Topology

/-! ## Differentiability of the determinant, the adjugate and the inverse

The determinant and the adjugate are polynomials in the entries, and the inverse is
`det⁻¹ • adjugate`, so entrywise differentiability passes to all three. -/

private lemma matrix_det_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

private lemma matrix_adjugate_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (a b : ι) :
    DifferentiableAt ℝ (fun y => (M y).adjugate a b) x := by
  simp_rw [Matrix.adjugate_apply]
  refine matrix_det_diff fun r c => ?_
  by_cases h : r = b
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hM r c

private lemma matrix_inv_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x)
    (hdet_ne : (M x).det ≠ 0) (a b : ι) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((matrix_det_diff hM).inv hdet_ne).mul (matrix_adjugate_diff hM a b)

/-! ## The product rule for the slice chart derivative -/

private lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords3 → ℝ) := rfl
  simp only [pd3, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

/-! ## The derivative of the inverse metric -/

private lemma eventually_det_ne_zero (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (h y).det ≠ 0 := by
  have hdetd : DifferentiableAt ℝ (fun y : Coords3 => (h y).det) x :=
    matrix_det_diff (M := h) hgD
  exact hdetd.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hdet)

private lemma eventually_ginv3_mul (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (i j : Fin 3) :
    ∀ᶠ y in 𝓝 x, ∑ k : Fin 3, ginv3 h y i k * h y k j = if i = j then 1 else 0 := by
  filter_upwards [eventually_det_ne_zero h hgD hdet] with y hy
  have hy' : IsUnit (h y).det := isUnit_iff_ne_zero.mpr hy
  have h' := Matrix.nonsing_inv_mul (h y) hy'
  have hij := congrFun (congrFun h' i) j
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hij

private lemma ginv3_differentiableAt (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => ginv3 h y a b) x := by
  simpa [ginv3] using matrix_inv_diff (M := h) hgD hdet a b

private lemma pd3_ginv3_aux (h : Field3) (x : Coords3)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
  have hgiD : ∀ i k, DifferentiableAt ℝ (fun y => ginv3 h y i k) x :=
    fun i k => ginv3_differentiableAt h hgD hdet i k
  have hInvR : ∀ k j, ∑ e : Fin 3, h x k e * ginv3 h x e j = if k = j then 1 else 0 := by
    intro k j
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have hkj := congrFun (congrFun h' k) j
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hkj
  have hderiv : ∀ j : Fin 3,
      (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x = 0 := by
    intro j
    have hconst : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x = 0 := by
      have hev : (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j)
          =ᶠ[𝓝 x] fun _ => if i = j then 1 else 0 :=
        eventually_ginv3_mul h hgD hdet i j
      rw [pd3, hev.fderiv_eq]
      simp
    have hexp : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
        = (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x := by
      have hsum : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := by
        simp only [pd3]
        rw [fderiv_fun_sum (u := Finset.univ)
          (A := fun k y => ginv3 h y i k * h y k j)
          (fun k _ => (hgiD i k).mul (hgD k j)), sum_apply]
      calc pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := hsum
        _ = ∑ k : Fin 3, (pd3 a (fun y => ginv3 h y i k) x * h x k j
              + ginv3 h x i k * pd3 a (fun y => h y k j) x) :=
            Finset.sum_congr rfl fun k _ => pd3_mul a _ _ x (hgiD i k) (hgD k j)
        _ = _ := Finset.sum_add_distrib
    rw [← hexp, hconst]
  have hmain : (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
        * (∑ j : Fin 3, h x k j * ginv3 h x j b))
      + ∑ k : Fin 3, ginv3 h x i k * (∑ j : Fin 3, pd3 a (fun y => h y k j) x
        * ginv3 h x j b) = 0 := by
    have hzero : (∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          * ginv3 h x j b)
        + ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
          * ginv3 h x j b = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← add_mul, hderiv j, zero_mul]
    have h1 : ∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        * ginv3 h x j b
        = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
          * (∑ j : Fin 3, h x k j * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
        * ginv3 h x j b
        = ∑ k : Fin 3, ginv3 h x i k
          * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← h1, ← h2]
    exact hzero
  have hcoef : ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
      * (∑ j : Fin 3, h x k j * ginv3 h x j b) = pd3 a (fun y => ginv3 h y i b) x := by
    simp only [hInvR]
    simp
  rw [hcoef] at hmain
  have hgoal : ∑ k : Fin 3, ginv3 h x i k
      * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b)
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hgoal] at hmain
  linarith [hmain]

variable {h : Field3} {x : Coords3}

private lemma ginv3_symm (_hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a)
    (d e : Fin 3) : ginv3 h x d e = ginv3 h x e d := by
  have hT : (h x)ᵀ = h x := by
    ext a b
    exact hsym b a
  calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
    _ = ((h x)ᵀ)⁻¹ d e := by rw [hT]
    _ = (((h x)⁻¹)ᵀ) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((h x)⁻¹) e d := rfl
    _ = ginv3 h x e d := rfl

private lemma sum_ginv3_mul_metric (hdet : IsUnit (h x).det) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (h x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc

private lemma sum_ginv3_mul_metric' (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv3_mul_metric hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv3_symm hdet hsym e d]

/-- The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind. -/
private lemma sum_christoffel3_mul_metric (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
  have hsum : ∀ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv3_mul_metric' hdet hsym d c
  calc ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = ∑ e : Fin 3, ∑ d : Fin 3, ((1 / 2 : ℝ) * ginv3 h x e d *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x)) * h x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel3, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 3, ∑ d : Fin 3, ginv3 h x e d * h x e c *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c) *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
        simp only [hsum]
        simp

/-- Metric compatibility of the three-dimensional chart connection: the derivative of a component
of `h` is the Christoffel symbol contracted with `h`. -/
private lemma pd3_metric_eq_christoffel3 (hdet : IsUnit (h x).det)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  have hbc : pd3 a (fun z => h z c b) x = pd3 a (fun z => h z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 3, christoffel3 h e a c x * h x b e
      = ∑ e : Fin 3, christoffel3 h e a c x * h x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [sum_christoffel3_mul_metric hdet (fun a b => hsym x a b) a b c, h2,
    sum_christoffel3_mul_metric hdet (fun a b => hsym x a b) a c b, hbc]
  ring

/-- Metric compatibility of the inverse slice metric. -/
private lemma pd3_ginv3_christoffel (h : Field3) {x : Coords3}
    (hh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a c b : Fin 3) :
    pd3 b (fun y => ginv3 h y a c) x
      = -(∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x)
        - ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
  -- the right inverse, needed to contract the metric with the inverse metric
  have hInvR : ∀ e c : Fin 3, ∑ j : Fin 3, h x e j * ginv3 h x j c = if e = c then 1 else 0 := by
    intro e c
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have := congrFun (congrFun h' e) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using this
  have hInvL : ∀ c k : Fin 3, ∑ a : Fin 3, ginv3 h x a k * h x a c = if k = c then 1 else 0 := by
    intro c k
    have hsymx : ∀ a b : Fin 3, h x a b = h x b a := hsym x
    have h' := sum_ginv3_mul_metric' (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet) hsymx k c
    simpa using h'
  have hInvL' : ∀ a e : Fin 3, ∑ k : Fin 3, ginv3 h x a k * h x k e = if a = e then 1 else 0 := by
    intro a e
    have hsymg : ∀ d a : Fin 3, ginv3 h x d a = ginv3 h x a d :=
      fun d a => ginv3_symm (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet) (hsym x) d a
    rw [← hInvL e a]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hsymg d a]
  have hderiv : pd3 b (fun y => ginv3 h y a c) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c :=
    pd3_ginv3_aux h x hh hdet b a c
  have hcompat : ∀ k j : Fin 3, pd3 b (fun y => h y k j) x
      = (∑ e : Fin 3, christoffel3 h e b k x * h x e j)
        + ∑ e : Fin 3, christoffel3 h e b j x * h x k e :=
    fun k j => pd3_metric_eq_christoffel3 (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet)
      hsym b k j
  rw [hderiv]
  -- expand the metric derivative and split the two Christoffel sums
  have hexp : ∑ j : Fin 3, ∑ k : Fin 3,
        ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c
      = (∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x)
        + ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
    have h1 : ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
        = ∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x := by
      have : ∀ k : Fin 3, ∑ j : Fin 3,
            ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
          = ginv3 h x a k * christoffel3 h c b k x := by
        intro k
        calc ∑ j : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
            = ∑ j : Fin 3, ∑ e : Fin 3,
                ginv3 h x a k * christoffel3 h e b k x * (h x e j * ginv3 h x j c) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : Fin 3, ginv3 h x a k * christoffel3 h e b k x
                * (∑ j : Fin 3, h x e j * ginv3 h x j c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum]
          _ = ginv3 h x a k * christoffel3 h c b k x := by
                simp only [hInvR]
                simp
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => this k
    -- the second sum
    have h2 : ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
        = ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
      have : ∀ j : Fin 3, ∑ k : Fin 3,
            ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
          = christoffel3 h a b j x * ginv3 h x j c := by
        intro j
        calc ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
            = ∑ k : Fin 3, ∑ e : Fin 3,
                ginv3 h x a k * h x k e * (christoffel3 h e b j x * ginv3 h x j c) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : Fin 3, (∑ k : Fin 3, ginv3 h x a k * h x k e)
                * (christoffel3 h e b j x * ginv3 h x j c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_mul]
          _ = christoffel3 h a b j x * ginv3 h x j c := by
                simp only [hInvL']
                simp
      exact Finset.sum_congr rfl fun j _ => this j
    calc ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c
        = ∑ j : Fin 3, ∑ k : Fin 3,
            ginv3 h x a k * ((∑ e : Fin 3, christoffel3 h e b k x * h x e j)
              + ∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hcompat k j]
      _ = (∑ j : Fin 3, ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c)
            + ∑ j : Fin 3, ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_add, add_mul]
      _ = _ := by rw [h1, h2]
  rw [hexp]
  ring

/-- The chart derivative of a sum of functions over the three indices. -/
private lemma pd3_sum (b : Fin 3) (f : Fin 3 → Coords3 → ℝ) (x : Coords3)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd3 b (fun y => ∑ i : Fin 3, f i y) x = ∑ i : Fin 3, pd3 b (f i) x := by
  have hd : HasFDerivAt (fun y => ∑ i : Fin 3, f i y) (∑ i : Fin 3, fderiv ℝ (f i) x) x := by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hf i).hasFDerivAt
  rw [pd3, hd.fderiv]
  simp [sum_apply, pd3]



/-- The chart derivative of the trace of a two-tensor is the trace of its covariant derivative.
The metric must be symmetric as a field near the point; the tensor need not be symmetric. -/
private lemma trace_derivative3 (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => k y a c) x)
    (hdet : (h x).det ≠ 0) (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a)
    (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  have hgD : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a c) x :=
    fun a c => ginv3_differentiableAt h hh hdet a c
  have hsumD : ∀ a : Fin 3, DifferentiableAt ℝ
      (fun y => ∑ c : Fin 3, ginv3 h y a c * k y a c) x := by
    intro a
    have h := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun c y => ginv3 h y a c * k y a c)
      (A' := fun c => fderiv ℝ (fun y => ginv3 h y a c * k y a c) x)
      fun c _ => ((hgD a c).mul (hk a c)).hasFDerivAt
    exact h.differentiableAt
  -- differentiate the trace term by term
  have hstep : pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3,
          (pd3 b (fun y => ginv3 h y a c) x * k x a c
            + ginv3 h x a c * pd3 b (fun y => k y a c) x) := by
    simp only [tr3]
    rw [pd3_sum b (fun a y => ∑ c : Fin 3, ginv3 h y a c * k y a c) x hsumD]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd3_sum b (fun c y => ginv3 h y a c * k y a c) x
      (fun c => (hgD a c).mul (hk a c))]
    exact Finset.sum_congr rfl fun c _ => pd3_mul b _ _ x (hgD a c) (hk a c)
  -- the derivative of the inverse metric, through the Christoffel symbols
  have hginv : ∀ a c : Fin 3, pd3 b (fun y => ginv3 h y a c) x
      = -(∑ kk : Fin 3, ginv3 h x a kk * christoffel3 h c b kk x)
        - ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c :=
    fun a c => pd3_ginv3_christoffel h hh hdet hsym a c b
  rw [hstep]
  -- the remaining identity is a relabelling of the summation indices
  simp only [hginv, covDeriv3, Fin.sum_univ_three]
  ring

/-- The chart derivative of the trace of a symmetric two-tensor is the trace of its covariant
derivative. -/
theorem solution (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => k y a c) x)
    (hdet : IsUnit (h x).det) (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a)
    (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  have hdet' : (h x).det ≠ 0 := hdet.ne_zero
  exact trace_derivative3 h k x
    (fun a c => (hh a c).differentiableAt_one)
    (fun a c => (hk a c).differentiableAt_one) hdet' hsym b
