-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_10_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:05:59.348005+00:00
-- url     : https://prove2.me/submissions/c9b39998-43d6-4e4b-932f-e4745d69f7f0

import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S
import Definitions.hex_f5.hex_17.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ea.hex_13.Def_RNotes_Foundation_JacobiWeightedCube
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_10_1`

Title: Cubic remainder in the local theta coordinate.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.10.1, p. 304.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter Asymptotics
open scoped Topology

noncomputable section

/-- The aligned factor family in the cubic-product proof. -/
private def t13101_alpha (x u : ℂ) (k : ℕ) : ℂ :=
  (1 - x^(k+1)) * (1 - x^(k+1)/u) * (1 - u*x^(k+1))

private theorem t13101_qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := rfl

/-- Finite-prefix factorization of `qPochInf`. -/
private theorem t13101_shift (a x : ℂ) (hx : ‖x‖ < 1) (n : ℕ) :
    qPochInf a x = RNotes.Upstream.finiteQPoch a x n * qPochInf (a * x^n) x := by
  rw [t13101_qPochInf_eq, t13101_qPochInf_eq]
  exact RNotes.qPochhammerInfinity_eq_finite_mul_shift a x hx n

/-- `ch13S q = (q²;q²)_∞^3`, the weighted cubic identity. -/
private theorem t13101_S_eq (q : ℂ) (hq : ‖q‖ < 1) :
    ch13S q = qPochInf (q^2) (q^2) ^ 3 := by
  have hx : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [ch13S, t13101_qPochInf_eq]
  change (∑' j : ℕ, (-1 : ℂ) ^ j * (2 * (j : ℂ) + 1) * q ^ (j * j + j)) =
    RNotes.eulerFunction (q^2) ^ 3
  rw [RNotes.JacobiWeightedCube.eulerFunction_cube_unilateral (q^2) hx]
  apply tsum_congr
  intro m
  rw [← pow_mul]
  have h1 : (2 * (m : ℂ) + 1) = ((2*m+1 : ℕ) : ℂ) := by push_cast; ring
  have h2 : m*m+m = 2*(m*(m+1)/2) := by
    rw [Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)]
    ring
  rw [h1, h2]

/-- Splitting the theta product at `w`: `ThetaF(q, q/(w-1)) = w · E(w)`. -/
private theorem t13101_split (q w : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw1 : w ≠ 1) :
    ch13ThetaF q (q/(w-1)) =
      w * (qPochInf (q^2) (q^2) * qPochInf ((q^2)/(1-w)) (q^2) *
        qPochInf ((1-w)*(q^2)) (q^2)) := by
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hq2 : q^2 ≠ 0 := pow_ne_zero 2 hq0
  have h1 : -(q/(w-1)) * q = (q^2)/(1-w) := by
    field_simp
    ring
  have h2 : -(q/(w-1))⁻¹ * q = 1 - w := by
    field_simp
    ring
  have hq2norm : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hshift := t13101_shift (1-w) (q^2) hq2norm 1
  simp only [pow_one] at hshift
  have hfin : RNotes.Upstream.finiteQPoch (1-w) (q^2) 1 = w := by
    rw [RNotes.finiteQPoch_eq_qPochhammerFactor_prod]
    simp [RNotes.qPochhammerFactor]
  rw [ch13ThetaF, h1, h2, hshift, hfin]
  ring

/-- The aligned product `E(w)` converges. -/
private theorem t13101_alpha_hasProd (q w : ℂ) (hq : ‖q‖ < 1) (hw1 : w ≠ 1) :
    HasProd (fun k => t13101_alpha (q^2) (1-w) k)
      (qPochInf (q^2) (q^2) * qPochInf ((q^2)/(1-w)) (q^2) *
        qPochInf ((1-w)*(q^2)) (q^2)) := by
  have hx : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 : HasProd (fun k => 1 - q^2 * (q^2)^k) (qPochInf (q^2) (q^2)) :=
    RNotes.qPochhammer_converges (q^2) (q^2) hx
  have h2 : HasProd (fun k => 1 - ((q^2)/(1-w)) * (q^2)^k)
      (qPochInf ((q^2)/(1-w)) (q^2)) :=
    RNotes.qPochhammer_converges ((q^2)/(1-w)) (q^2) hx
  have h3 : HasProd (fun k => 1 - (((1-w)*q^2)) * (q^2)^k)
      (qPochInf ((1-w)*q^2) (q^2)) :=
    RNotes.qPochhammer_converges ((1-w)*q^2) (q^2) hx
  have h123 := (h1.mul h2).mul h3
  convert h123 using 1
  funext k
  simp only [t13101_alpha]
  rw [pow_succ' (q^2) k]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Asymptotics
open scoped Topology
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Asymptotics.IsBigO (nhds (0 : ℂ))
      (fun w : ℂ => ch13ThetaF q (q / (w - 1)) - w * ch13S q)
      (fun w : ℂ => w ^ 3) := by
  have hx : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let G : ℂ → ℂ := fun w => qPochInf (q^2 / (1 - w)) (q^2) * qPochInf ((1 - w) * q^2) (q^2)
  have hU : Metric.ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds (0:ℂ) one_pos
  have hne : ∀ w ∈ Metric.ball (0:ℂ) 1, (1 - w) ≠ 0 := by
    intro w hw h
    have h1 : w = 1 := by linear_combination -h
    simp [h1] at hw
  have hPd := RNotes.PartII.Chapter06.ClearedSeed637.poch_differentiable637 (q^2) hx
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    intro w hw
    have h1w : DifferentiableAt ℂ (fun w : ℂ => q^2 / (1 - w)) w := by
      fun_prop (disch := exact hne w hw)
    have h2w : DifferentiableAt ℂ (fun w : ℂ => (1 - w) * q^2) w := by fun_prop
    exact (((hPd _).comp w h1w).mul ((hPd _).comp w h2w)).differentiableWithinAt
  have hsym : ∀ w : ℂ, 1 - w ≠ 0 → G (-w / (1 - w)) = G w := by
    intro w hw
    have e : 1 - -w / (1 - w) = (1 - w)⁻¹ := by
      calc 1 - -w / (1 - w) = ((1 - w) + w) / (1 - w) := by
              rw [add_div, div_self hw]; ring
        _ = (1 - w)⁻¹ := by rw [sub_add_cancel, one_div]
    simp only [G]
    rw [e, div_inv_eq_mul, inv_mul_eq_div, mul_comm (q^2) (1 - w)]
    exact mul_comm _ _
  have hD := (hGd.differentiableAt hU).hasDerivAt
  have hσ : HasDerivAt (fun w : ℂ => -w / (1 - w)) (-1) 0 := by
    have h := (hasDerivAt_id (0:ℂ)).neg.div
      ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id (0:ℂ))) (by norm_num)
    convert h using 1 <;> (try rfl) <;> norm_num
  have hcomp : HasDerivAt (G ∘ fun w : ℂ => -w / (1 - w)) (deriv G 0 * -1) 0 := by
    have hD' : HasDerivAt G (deriv G 0) ((fun w : ℂ => -w / (1 - w)) 0) := by
      simpa using hD
    exact HasDerivAt.comp 0 hD' hσ
  have hev : (G ∘ fun w : ℂ => -w / (1 - w)) =ᶠ[𝓝 0] G := by
    filter_upwards [hU] with w hw
    exact hsym w (hne w hw)
  have hD0 : deriv G 0 = 0 := by
    have h := hD.unique (hcomp.congr_of_eventuallyEq hev.symm)
    linear_combination (1/2 : ℂ) * h
  have hdsl : DifferentiableOn ℂ (dslope G 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope hU).mpr hGd
  have hdO : (dslope G 0) =O[𝓝 (0:ℂ)] (fun w : ℂ => w) := by
    have h := (hdsl.differentiableAt hU).hasDerivAt.isBigO_sub
    rw [dslope_same, hD0] at h
    simpa using h
  have hev2 : (fun w : ℂ => ch13ThetaF q (q / (w - 1)) - w * ch13S q) =ᶠ[𝓝 0]
      (fun w : ℂ => qPochInf (q^2) (q^2) * (w^2 * dslope G 0 w)) := by
    filter_upwards [hU] with w hw
    have hw1 : w ≠ 1 := fun h => hne w hw (by rw [h, sub_self])
    have hs := sub_smul_dslope G 0 w
    rw [smul_eq_mul, sub_zero] at hs
    have hG0 : G 0 = qPochInf (q^2) (q^2) * qPochInf (q^2) (q^2) := by
      simp only [G, sub_zero, div_one, one_mul]
    have hGw : G w = qPochInf (q^2 / (1 - w)) (q^2) * qPochInf ((1 - w) * q^2) (q^2) := rfl
    have hw2 : w^2 * dslope G 0 w = w * (G w - G 0) := by rw [← hs]; ring
    rw [t13101_split q w hq0 hq hw1, t13101_S_eq q hq, hw2, hGw, hG0]
    ring
  have hO : (fun w : ℂ => qPochInf (q^2) (q^2) * (w^2 * dslope G 0 w))
      =O[𝓝 (0:ℂ)] (fun w : ℂ => w^3) := by
    have h := ((isBigO_refl (fun w : ℂ => w^2) (𝓝 (0:ℂ))).mul hdO).const_mul_left
      (qPochInf (q^2) (q^2))
    exact h.trans_eventuallyEq (Filter.Eventually.of_forall fun w => by beta_reduce; ring)
  exact hO.congr' hev2.symm Filter.EventuallyEq.rfl
