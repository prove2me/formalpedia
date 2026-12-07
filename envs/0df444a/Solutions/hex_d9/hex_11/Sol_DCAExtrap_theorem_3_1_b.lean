-- Prove2me | solution 1 for DCAExtrap.theorem_3_1_b
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:40:35.813674+00:00
-- url     : https://prove2.me/submissions/98061322-d51e-4f27-baaf-3652421ac678

import Mathlib
import Definitions.hex_ff.hex_8b.Def_DCAExtrap_Assumption1
import Definitions.hex_3c.hex_73.Def_DCAExtrap_IsDCAeRun

open scoped InnerProductSpace
open Filter Topology DCAExtrap

namespace DCAExtrapH


lemma slope_ge {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * c ≤ γ t - γ 0) : c ≤ D := by
  have ht := hγ.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [le_inv_mul_iff₀ htm.1]
  exact h t htm

lemma slope_le {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t - γ 0 ≤ t * c) : D ≤ c := by
  have ht := hγ.tendsto_slope_zero_right
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [inv_mul_le_iff₀ htm.1]
  exact h t htm

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hψ : HasFDerivAt ψ ψ' y) (d : E) :
    HasDerivAt (fun t : ℝ => ψ (y + t • d)) (ψ' d) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have h2 : HasFDerivAt ψ ψ' (y + (0 : ℝ) • d) := by simpa using hψ
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma convex_first_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hc : ConvexOn ℝ Set.univ ψ)
    (hψ : HasFDerivAt ψ ψ' y) (z : E) : ψ y + ψ' (z - y) ≤ ψ z := by
  have := slope_le (c := ψ z - ψ y) (line_deriv hψ (z - y)) (by
    intro t ht
    have hconv := hc.2 (Set.mem_univ y) (Set.mem_univ z) (show 0 ≤ 1 - t by linarith [ht.2])
      ht.1.le (by ring)
    have heq : (1 - t) • y + t • z = y + t • (z - y) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq] at hconv
    simp only [smul_eq_mul, zero_smul, add_zero] at hconv ⊢
    linarith)
  linarith

lemma inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (y d : E) : ⟪gradient φ y, d⟫_ℝ = fderiv ℝ φ y d := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

theorem thm31a {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) (k : ℕ) :
    objF f g h (x (k + 1)) + ((L * bregman φ (x k) (x (k + 1)) : ℝ) : EReal) ≤
      objF f g h (x k) + ((δ * L * bregman φ (prev x k) (x k) : ℝ) : EReal) := by
  set y := extrap x β k with hy
  set xp := x (k + 1) with hxp
  set x0 := x k with hx0
  set v := L • gradient φ y - gradient f y + ξ k with hv
  have hmin := hrun.isMin k
  rw [← hy] at hmin
  have hfd : Differentiable ℝ f := hA1.f_contDiff.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable one_ne_zero
  obtain ⟨hgbot, -, -, hgconv⟩ := hA1.g_properClosedConvex
  -- case g x0 = ⊤
  by_cases hgx : g x0 = ⊤
  · have : objF f g h x0 = ⊤ := by
      simp [objF, hgx]
    rw [this, EReal.top_add_coe]
    exact le_top
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g x0 = b := ⟨(g x0).toReal, (EReal.coe_toReal hgx (hgbot _)).symm⟩
  have hm0 := isMinOn_iff.mp hmin x0 (Set.mem_univ _)
  simp only [objG] at hm0
  rw [← hxp] at hm0
  have hgxp : g xp ≠ ⊤ := by
    intro htop
    rw [htop, hb] at hm0
    rw [EReal.coe_add_top, EReal.top_sub_coe] at hm0
    rw [← EReal.coe_add, ← EReal.coe_sub] at hm0
    exact EReal.coe_ne_top _ (top_le_iff.mp hm0)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g xp = a := ⟨(g xp).toReal, (EReal.coe_toReal hgxp (hgbot _)).symm⟩
  -- (A) three-point inequality from minimality along the segment
  have hA : a - b + ⟪v, x0 - xp⟫_ℝ ≤ L * fderiv ℝ φ xp (x0 - xp) := by
    have hd := line_deriv ((hφd xp).hasFDerivAt.const_mul L) (x0 - xp)
    refine slope_ge (γ := fun t : ℝ => L * φ (xp + t • (x0 - xp))) (by simpa using hd) ?_
    intro t ht
    have hut := isMinOn_iff.mp hmin (xp + t • (x0 - xp)) (Set.mem_univ _)
    simp only [objG] at hut
    rw [← hxp] at hut
    have hepi : (1 - t) • (xp, a) + t • (x0, b) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
      hgconv (by simp [ha]) (by simp [hb]) (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
        (by ring)
    have heq : (1 - t) • xp + t • x0 = xp + t • (x0 - xp) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, heq] at hepi
    rw [ha] at hut
    have h2 : ((L * φ (xp + t • (x0 - xp)) : ℝ) : EReal) + g (xp + t • (x0 - xp)) -
        ((⟪v, xp + t • (x0 - xp)⟫_ℝ : ℝ) : EReal) ≤
        (((L * φ (xp + t • (x0 - xp))) + ((1 - t) * a + t * b) -
          ⟪v, xp + t • (x0 - xp)⟫_ℝ : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_add]
      exact EReal.sub_le_sub (add_le_add_right hepi _) le_rfl
    have h3 := hut.trans h2
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h3
    simp only [zero_smul, add_zero, inner_add_right, inner_smul_right] at h3 ⊢
    nlinarith
  -- (B) convexity of Lφ - f at y
  have hB := convex_first_order hA1.convex_Lφ_sub_f
    (((hφd y).hasFDerivAt.const_mul L).sub (hfd y).hasFDerivAt) xp
  -- (C) convexity of lφ + f at y
  have hC := convex_first_order hA1.convex_lφ_add_f
    (((hφd y).hasFDerivAt.const_mul l).add (hfd y).hasFDerivAt) x0
  -- (D) subgradient of h
  have hD := ((hrun.ξ_mem k).2 xp)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← hx0] at hD
  -- (E) extrapolation condition
  have hE := hrun.extrap_cond k
  rw [← hy, ← hx0] at hE
  -- reduce goal to reals
  have hobj : ∀ z (c : ℝ), g z = (c : EReal) → objF f g h z = ((f z + c - h z : ℝ) : EReal) := by
    intro z c hc
    simp [objF, hc, EReal.coe_add, EReal.coe_sub]
  rw [hobj xp a ha, hobj x0 b hb, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at hB hC
  simp only [bregman] at hE ⊢
  simp only [← inner_grad] at hA hB hC hE ⊢
  simp only [hv, inner_add_left, inner_sub_left, inner_smul_left, inner_sub_right,
    RCLike.conj_to_real] at hA hB hC hD hE ⊢
  nlinarith

lemma bregman_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} {ρ : ℝ} (hφ : StrongConvexOn Set.univ ρ φ) (hd : Differentiable ℝ φ) (z y : E) :
    ρ / 2 * ‖z - y‖ ^ 2 ≤ bregman φ z y := by
  have hc := (strongConvexOn_iff_convex).mp hφ
  have hder : HasFDerivAt (fun x => φ x - ρ / 2 * ‖x‖ ^ 2)
      (fderiv ℝ φ y - (ρ / 2) • (2 • innerSL ℝ y)) y :=
    (hd y).hasFDerivAt.sub ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (ρ / 2))
  have := convex_first_order hc hder z
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  simp only [bregman, inner_grad]
  have hn : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪y, z - y⟫_ℝ - ‖y‖ ^ 2 := by
    rw [@norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring
  rw [hn]
  push_cast at this
  nlinarith

lemma g_ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) (k : ℕ) :
    g (x (k + 1)) ≠ ⊤ := by
  obtain ⟨hgbot, ⟨u, hu⟩, -, -⟩ := hA1.g_properClosedConvex
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g u = b := ⟨(g u).toReal, (EReal.coe_toReal hu (hgbot _)).symm⟩
  have hm0 := isMinOn_iff.mp (hrun.isMin k) u (Set.mem_univ _)
  simp only [objG] at hm0
  intro htop
  rw [htop, hb, EReal.coe_add_top, EReal.top_sub_coe, ← EReal.coe_add, ← EReal.coe_sub] at hm0
  exact EReal.coe_ne_top _ (top_le_iff.mp hm0)

end DCAExtrapH

open DCAExtrapH in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) :
    Summable (fun k => ‖x k - prev x k‖ ^ 2) ∧
      Tendsto (fun k => ‖x k - prev x k‖) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hφρ⟩ := hA1.φ_strongConvex
  obtain ⟨α, hα⟩ := hA1.F_bddBelow
  have hL := hA1.L_pos
  have hδ1 := hrun.δ_lt_one
  have hδ0 := hrun.δ_pos
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable one_ne_zero
  obtain ⟨hgbot, -, -, -⟩ := hA1.g_properClosedConvex
  set Fr : ℕ → ℝ := fun n => f (x n) + (g (x n)).toReal - h (x n) with hFr
  have hobj : ∀ n, objF f g h (x (n + 1)) = ((Fr (n + 1) : ℝ) : EReal) := by
    intro n
    have := EReal.coe_toReal (g_ne_top hA1 hrun n) (hgbot _)
    simp only [objF, hFr]
    rw [← this]; simp [EReal.coe_add, EReal.coe_sub]
  have hFα : ∀ n, α ≤ Fr (n + 1) := by
    intro n; have := hα (x (n + 1)); rw [hobj] at this; exact_mod_cast this
  set a : ℕ → ℝ := fun n => L * bregman φ (x n) (x (n + 1)) with ha
  have hbg : ∀ n, ρ / 2 * ‖x n - x (n + 1)‖ ^ 2 ≤ bregman φ (x n) (x (n + 1)) :=
    fun n => bregman_ge hφρ hφd _ _
  have ha0 : ∀ n, 0 ≤ a n := by
    intro n; have := hbg n; simp only [ha]
    exact mul_nonneg hL.le (le_trans (by positivity) this)
  have hstep : ∀ n, Fr (n + 2) + a (n + 1) ≤ Fr (n + 1) + δ * a n := by
    intro n
    have := thm31a hA1 hrun (n + 1)
    rw [hobj, hobj] at this
    simp only [prev] at this
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
    simp only [ha]; linarith
  have htel : ∀ N, (1 - δ) * ∑ n ∈ Finset.range N, a (n + 1) ≤
      Fr 1 + δ * a 0 - Fr (N + 1) - δ * a N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hstep N
      linarith
  have hsum : Summable (fun n => a (n + 1)) := by
    refine summable_of_sum_range_le (c := (Fr 1 + δ * a 0 - α) / (1 - δ))
      (fun n => ha0 _) (fun N => ?_)
    rw [le_div_iff₀ (by linarith), mul_comm]
    have := htel N; have := hFα N; have := ha0 N
    nlinarith
  have hs2 : Summable (fun n => ‖x (n + 2) - prev x (n + 2)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hsum.mul_left (2 / (L * ρ)))
    simp only [prev, ha]
    have := hbg (n + 1)
    rw [norm_sub_rev]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hs : Summable (fun k => ‖x k - prev x k‖ ^ 2) :=
    (summable_nat_add_iff 2).mp hs2
  refine ⟨hs, ?_⟩
  have ht := hs.tendsto_atTop_zero
  have := (Real.continuous_sqrt.tendsto 0).comp ht
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
