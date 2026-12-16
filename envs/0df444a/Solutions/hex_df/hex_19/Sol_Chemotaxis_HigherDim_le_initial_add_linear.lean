-- Prove2me | solution 1 for Chemotaxis.HigherDim.le_initial_add_linear
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:11:40.856403+00:00
-- url     : https://prove2.me/submissions/8f7a0475-d3f8-48ec-9199-a270664527aa

import Definitions.hex_ad.hex_1c.Def_Chemotaxis_HigherDim_UpperBound
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.HigherDim
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
/-- The gradient and Fréchet derivative have the same norm. -/
lemma norm_gradient_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]
/-- Adding a constant and a multiple of the defining function changes the gradient linearly. -/
lemma barrier_gradient {n : ℕ} {g φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x)
    (hφ : DifferentiableAt ℝ φ x) (c κ : ℝ) :
    gradient (fun y => (g y + c) + κ * φ y) x = gradient g x + κ • gradient φ x := by
  have hd := (hg.hasFDerivAt.add_const c).add (hφ.hasFDerivAt.const_mul κ)
  have he : fderiv ℝ (fun y => (g y + c) + κ * φ y) x =
      fderiv ℝ g x + κ • fderiv ℝ φ x := hd.fderiv
  simp only [gradient, he, map_add, map_smul]
/-- A nonpositive power controls the weighted derivative, including at a zero of the base. -/
lemma rpow_weighted_le {m A z v ε R : ℝ} (hm : m ≤ 1) (hA : 0 ≤ A)
    (hz : 0 ≤ z) (hzv : z ≤ v) (hε : 0 < ε) (hεv : ε ≤ v) (hR : 0 ≤ R) :
    v ^ (m - 1) * (A * z ^ (1 - m) + R) ≤ A + ε ^ (m - 1) * R := by
  have hv : 0 < v := hε.trans_le hεv
  have hvp : 0 ≤ v ^ (m - 1) := Real.rpow_nonneg hv.le _
  have hzpow := Real.rpow_le_rpow hz hzv (show 0 ≤ 1 - m by linarith)
  have hcancel : v ^ (m - 1) * v ^ (1 - m) = 1 := by
    rw [← Real.rpow_add hv, show (m - 1) + (1 - m) = 0 by ring, Real.rpow_zero]
  have hbase := mul_le_mul_of_nonneg_left hzpow hvp
  rw [hcancel] at hbase
  have hmain := mul_le_mul_of_nonneg_left hbase hA
  have hneg := Real.rpow_le_rpow_of_nonpos hε hεv (show m - 1 ≤ 0 by linarith)
  have herr := mul_le_mul_of_nonneg_right hneg hR
  nlinarith only [hmain, herr]
/-- Scalar drift and reaction are bounded uniformly at a positive barrier contact. -/
lemma nonlinear_contact_bound {χ m a b α A K M ε z v R p d : ℝ}
    (hχ : 0 ≤ χ) (hm : 0 ≤ m) (hm1 : m ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hε : 0 < ε) (hz : 0 ≤ z) (hzv : z ≤ v)
    (hεv : ε ≤ v) (hvM : v ≤ M) (hR : 0 ≤ R)
    (hp : |p| ≤ K * (A * z ^ (1 - m) + R)) (hd : |d| ≤ K) :
    -χ * (m * v ^ (m - 1) * p + d * v ^ m) + v * (a - b * v ^ α) ≤
      χ * K * (m * A + M ^ m) + a * M + χ * m * ε ^ (m - 1) * K * R := by
  have hv : 0 < v := hε.trans_le hεv
  have hvp : 0 ≤ v ^ (m - 1) := Real.rpow_nonneg hv.le _
  have hvm : 0 ≤ v ^ m := Real.rpow_nonneg hv.le _
  have hweighted := rpow_weighted_le hm1 hA hz hzv hε hεv hR
  have hpneg : -p ≤ K * (A * z ^ (1 - m) + R) := (neg_le_abs p).trans hp
  have hdneg : -d ≤ K := (neg_le_abs d).trans hd
  have hpbound := mul_le_mul_of_nonneg_left hpneg (mul_nonneg hm hvp)
  have hwbound := mul_le_mul_of_nonneg_left hweighted (mul_nonneg hm hK)
  have hdbound := mul_le_mul_of_nonneg_right hdneg hvm
  have hmpow := Real.rpow_le_rpow hv.le hvM hm
  have hMbound := mul_le_mul_of_nonneg_left hmpow hK
  have htransport :
      -(m * v ^ (m - 1) * p + d * v ^ m) ≤
        K * (m * A + M ^ m) + m * ε ^ (m - 1) * K * R := by
    nlinarith only [hpbound, hwbound, hdbound, hMbound]
  have hchi := mul_le_mul_of_nonneg_left htransport hχ
  have hkill : 0 ≤ v * b * v ^ α :=
    mul_nonneg (mul_nonneg hv.le hb) (Real.rpow_nonneg hv.le _)
  have hlinear := mul_le_mul_of_nonneg_left hvM ha
  nlinarith only [hchi, hkill, hlinear]
end Chemotaxis.HigherDim
end

open Chemotaxis
open Chemotaxis.HigherDim
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff

theorem solution {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {χ m a b α A B K L M T ε : ℝ} (hχ : 0 ≤ χ) (hm : 0 < m) (hm1 : m < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : B + χ * K * (m * A + M ^ m) + a * M < L) (hLT : L * T ≤ 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hgA : ∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - m)) (hgB : ∀ x ∈ Ω, Δ g x ≤ B)
    (hgM : ∀ x ∈ closure Ω, g x + 3 ≤ M) (hgn : ∀ x ∈ frontier Ω, fderiv ℝ g x = 0)
    {u D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Ico 0 T ×ˢ closure Ω))
    (hinit : ∀ x ∈ closure Ω, u 0 x = g x + ε)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 < u t x)
    (hus : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => u s x) t)
    (hun : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hGD : ∀ t ∈ Ioo 0 T, (∀ y ∈ closure Ω, u t y ≤ M) →
      ∀ x ∈ Ω, ‖G t x‖ ≤ K ∧ |D t x| ≤ K)
    (heq : ∀ t ∈ Ioo 0 T, (∀ y ∈ closure Ω, u t y ≤ M) → ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x
        - χ * (m * u t x ^ (m - 1) * inner ℝ (G t x) (gradient (u t) x) +
          D t x * u t x ^ m) + u t x * (a - b * u t x ^ α)) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ g x + ε + L * t := by
  intro t ht x hx
  have hM : 0 ≤ M := by
    have hu0 := hpos 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩ x hx
    rw [hinit x hx] at hu0
    linarith [hgM x hx]
  let R := B + χ * K * (m * A + M ^ m) + a * M
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg
      (add_nonneg hB (mul_nonneg (mul_nonneg hχ hK)
        (add_nonneg (mul_nonneg hm.le hA) (Real.rpow_nonneg hM m))))
      (mul_nonneg ha hM)
  have hL0 : 0 < L := hR.trans_lt hL
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 hΩ.smooth 2
  have hgd := hg.differentiable (by norm_num)
  have hφd := hφ2.differentiable (by norm_num)
  obtain ⟨P, H, J, hP, hH, hJ, hgeom⟩ := exists_barrier_geometry hΩ
  apply le_of_small_error
  intro δ hδ hδ1
  let C := J + χ * m * ε ^ (m - 1) * K * H
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg hJ (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hχ hm.le)
        (Real.rpow_nonneg hε.le _)) hK) hH)
  obtain ⟨κ, hκ, hκP, hκC⟩ :=
    exists_small_positive hP hC hδ (sub_pos.mpr hL)
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y => (g y + (ε + δ + L * s)) + κ * φ y
  have hwS (s : ℝ) : ContDiff ℝ 2 (w s) :=
    (hg.add contDiff_const).add (hφ2.const_smul κ)
  have hwT (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
      HasDerivAt (fun r => w r y) L s := by
    exact (((((hasDerivAt_id s).const_mul L).const_add (ε + δ)).const_add
      (g y)).add_const (κ * φ y)).congr_deriv (mul_one L)
  have hbounds (s : ℝ) (hs : s ∈ Icc 0 t) (y : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ closure Ω) : g y + ε < w s y ∧ w s y ≤ M := by
    have hlow : -P ≤ φ y := (abs_le.mp (hgeom y hy).1).1
    have hp := mul_le_mul_of_nonneg_left hlow hκ.le
    have hn := mul_nonpos_of_nonneg_of_nonpos hκ.le (phi_nonpos hΩ hy)
    have hs0 : 0 ≤ L * s := mul_nonneg hL0.le hs.1
    have hs1 : L * s ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hs.2.trans ht.2.le) hL0.le).trans hLT
    dsimp [w]
    constructor
    · nlinarith only [hp, hs0, hκP]
    · linarith [hgM y hy]
  have huC : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) :=
    huc.mono (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, hq.2⟩)
  have hwC : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) := by
    have hgc := hg.continuous
    have hφc := hΩ.smooth.continuous
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2) := by
      dsimp [w]
      fun_prop
    exact hc.continuousOn
  have hstrict : ∀ s ∈ Icc 0 t, ∀ y ∈ closure Ω, u s y < w s y := by
    refine lt_of_strict_barrier hΩ huC hwC
      (fun s hs => hus s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s _ => (hwS s).contDiffOn)
      (fun s hs => hut s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s _ y _ => (hwT s y).differentiableAt)
      (fun y hy => ?_) ?_ ?_
    · rw [hinit y hy]
      exact (hbounds 0 ⟨le_rfl, ht.1⟩ y hy).1
    · intro s hs y hy
      rw [hun s ⟨hs.1, hs.2.trans_lt ht.2⟩ y hy]
      exact barrier_normal_pos hΩ hy (hgd y) (hgn y hy) (ε + δ + L * s) hκ
    · intro s hs y hy hall hequal hgrad hΔ
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hyc : y ∈ closure Ω := subset_closure hy
      have hcap : ∀ z ∈ closure Ω, u s z ≤ M :=
        fun z hz => (hall z hz).trans (hbounds s ⟨hs.1.le, hs.2⟩ z hz).2
      have hlow := (hbounds s ⟨hs.1.le, hs.2⟩ y hyc).1
      have hgv : g y ≤ u s y := by rw [hequal]; linarith
      have hev : ε ≤ u s y := by rw [hequal]; linarith [hg0 y]
      obtain ⟨hG, hD⟩ := hGD s hsT hcap y hy
      have hgradbound :
          ‖gradient (u s) y‖ ≤ A * g y ^ (1 - m) + κ * H := by
        rw [hgrad]
        change ‖gradient (fun z => (g z + (ε + δ + L * s)) + κ * φ z) y‖ ≤ _
        rw [barrier_gradient (hgd y) (hφd y) (ε + δ + L * s) κ]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ, norm_gradient_eq]
        exact add_le_add (hgA y)
          (mul_le_mul_of_nonneg_left (hgeom y hyc).2.1 hκ.le)
      have hp : |inner ℝ (G s y) (gradient (u s) y)| ≤
          K * (A * g y ^ (1 - m) + κ * H) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hG hgradbound (norm_nonneg _) hK)
      have hnonlin := nonlinear_contact_bound (α := α) hχ hm.le hm1.le ha hb hA hK hε
        (hg0 y) hgv hev (hcap y hyc) (mul_nonneg hκ.le hH) hp hD
      have hΔw : Δ (w s) y ≤ B + κ * J := by
        change Δ (fun z => (g z + (ε + δ + L * s)) + κ * φ z) y ≤ _
        rw [barrier_laplacian hg.contDiffAt hφ2.contDiffAt (ε + δ + L * s) κ]
        exact add_le_add (hgB y hy) (mul_le_mul_of_nonneg_left
          ((le_abs_self (Δ φ y)).trans (hgeom y hyc).2.2) hκ.le)
      rw [(hwT s y).deriv, heq s hsT hcap y hy]
      dsimp [R, C] at hκC
      nlinarith only [hΔ, hΔw, hnonlin, hκC]
  have hf := hstrict t ⟨ht.1, le_rfl⟩ x hx
  have hp := mul_nonpos_of_nonneg_of_nonpos hκ.le (phi_nonpos hΩ hx)
  dsimp [w] at hf
  linarith
