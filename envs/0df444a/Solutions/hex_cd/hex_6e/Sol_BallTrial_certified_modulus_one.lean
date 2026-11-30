-- Prove2me | solution 1 for BallTrial.certified_modulus_one
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:18:48.302701+00:00
-- url     : https://prove2.me/submissions/c5455b26-0c23-4101-9e37-3e3753be80eb

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh

open Set Complex ZetaReflection.EMHigh

namespace BallTrial

open Set Complex

/-- The center error and the variation over the ball consume the two parts of the margin. -/
theorem ball_ne_zero {F : ℂ → ℂ} {s c A : ℂ} {M r err : ℝ}
    (hM : 0 ≤ M) (hball : dist s c < r)
    (hcenter : ‖F c - A‖ ≤ err) (hvar : ‖F s - F c‖ ≤ M * dist s c)
    (hmargin : M * r + err < ‖A‖) : F s ≠ 0 := by
  intro hz
  rw [hz, zero_sub, norm_neg] at hvar
  have ht : ‖A‖ ≤ ‖F c - A‖ + ‖F c‖ := by
    simpa only [dist_eq_norm, sub_zero, norm_sub_rev A (F c)] using dist_triangle A (F c) 0
  linarith [mul_le_mul_of_nonneg_left hball.le hM]

def rectangle : Set ℂ := reProdIm (Icc (3 / 4) 1) (Icc (9999999 + 1 / 4) 10000000)

theorem rectangle_convex : Convex ℝ rectangle :=
  ((convex_Icc (3 / 4 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (9999999 + 1 / 4 : ℝ) 10000000).linear_preimage Complex.imLm)

/-- Version consuming the derivative bound in the accepted Masullo predecessor. -/
theorem rectangle_ne_zero {F : ℂ → ℂ} {c s A : ℂ} {M r err : ℝ}
    (hc : c ∈ rectangle) (hs : s ∈ rectangle) (hM : 0 ≤ M) (hball : dist s c < r)
    (hdiff : ∀ z ∈ rectangle, DifferentiableAt ℂ F z)
    (hder : ∀ z ∈ rectangle, ‖deriv F z‖ ≤ M)
    (hcenter : ‖F c - A‖ ≤ err) (hmargin : M * r + err < ‖A‖) : F s ≠ 0 := by
  apply ball_ne_zero hM hball hcenter _ hmargin
  simpa [dist_eq_norm] using rectangle_convex.norm_image_sub_le_of_norm_deriv_le hdiff hder hc hs

open Set Complex ZetaReflection.EMHigh

def err (K N : ℕ) : ℚ :=
  ((100002 + 9899999 + 2 * K : ℕ) : ℚ) ^ (2 * K + 1) / (3 * 6 ^ (2 * K) * (N : ℚ) ^ (2 * K))

def center (p : ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

theorem rectangle_parameters :
    rectangle = reProdIm (Icc (1 / 2 + 1 / ((1 : ℝ) + 3)) 1)
      (Icc (100000 + 9899999 + 1 / ((1 : ℝ) + 3)) (100000 + 9899999 + 1)) ∧
    (16 * (100003 + 9899999) : ℚ) = 160000032 := by norm_num [rectangle]

private theorem away {s : ℂ} (hs : s ∈ rectangle) : s ≠ 1 := by
  rintro rfl
  have hi : (9999999 + 1 / 4 : ℝ) ≤ (1 : ℂ).im := hs.2.1
  norm_num at hi

/-- The two published estimates are explicit hypotheses, so this lemma also
states exactly what a character-specific computation must supply. -/
theorem zeta_ball {K N : ℕ} {p : ℚ × ℚ} {r : ℚ} {s : ℂ}
    (hc : center p ∈ rectangle) (hs : s ∈ rectangle) (hball : dist s (center p) < (r : ℝ))
    (hencl : ‖riemannZeta (center p) - emFinite K (center p) N‖ ≤ (err K N : ℝ))
    (hder : ∀ z ∈ rectangle, ‖deriv riemannZeta z‖ ≤ 160000032)
    (hmargin : ((160000032 * r + err K N : ℚ) : ℝ) < ‖emFinite K (center p) N‖) :
    riemannZeta s ≠ 0 := by
  apply rectangle_ne_zero hc hs (by norm_num : (0 : ℝ) ≤ 160000032) hball
    (fun _ hz => differentiableAt_riemannZeta (away hz)) hder hencl
  exact_mod_cast hmargin

theorem modulus_one_ball (χ : DirichletCharacter ℂ 1) {K N : ℕ} {p : ℚ × ℚ} {r : ℚ} {s : ℂ}
    (hc : center p ∈ rectangle) (hs : s ∈ rectangle) (hball : dist s (center p) < (r : ℝ))
    (hencl : ‖riemannZeta (center p) - emFinite K (center p) N‖ ≤ (err K N : ℝ))
    (hder : ∀ z ∈ rectangle, ‖deriv riemannZeta z‖ ≤ 160000032)
    (hmargin : ((160000032 * r + err K N : ℚ) : ℝ) < ‖emFinite K (center p) N‖) :
    χ.LFunction s ≠ 0 := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact zeta_ball hc hs hball hencl hder hmargin

def Enclosure : Prop := ∀ (n k K N : ℕ), 1 ≤ K → 1 ≤ N →
    let margin : ℝ := 1 / ((k : ℝ) + 3)
    let left : ℝ := 1 / 2 + margin
    let bottom : ℝ := (100000 : ℝ) + n + margin
    let top : ℝ := (100000 : ℝ) + n + 1
    ∀ s ∈ Complex.reProdIm (Set.Icc left 1) (Set.Icc bottom top),
      ‖riemannZeta s - ZetaReflection.EMHigh.emFinite K s N‖ ≤
        ((((100002 + n + 2 * K : ℕ) : ℚ) ^ (2 * K + 1) /
          (3 * 6 ^ (2 * K) * (N : ℚ) ^ (2 * K)) : ℚ) : ℝ)

def DerivativeBound : Prop := ∀ (n k : ℕ),
    let margin : ℝ := 1 / ((k : ℝ) + 3)
    let left : ℝ := 1 / 2 + margin
    let bottom : ℝ := (100000 : ℝ) + n + margin
    let top : ℝ := (100000 : ℝ) + n + 1
    ∀ s ∈ Complex.reProdIm (Set.Icc left 1) (Set.Icc bottom top),
      ‖deriv riemannZeta s‖ ≤ (16 : ℝ) * (100003 + n)

/-- Consume the accepted full theorem signatures at the specified rectangle. -/
theorem checked_certified_modulus_one (enclosure : Enclosure) (derivative : DerivativeBound)
    (χ : DirichletCharacter ℂ 1) (K N : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (p : ℚ × ℚ) (r : ℚ) (s : ℂ) (hc : center p ∈ rectangle) (hs : s ∈ rectangle)
    (hball : dist s (center p) < (r : ℝ))
    (hm : ((160000032 * r + err K N : ℚ) : ℝ) < ‖emFinite K (center p) N‖) :
    riemannZeta s ≠ 0 ∧ χ.LFunction s ≠ 0 := by
  have hc' := hc
  rw [rectangle_parameters.1] at hc'
  have he := enclosure 9899999 1 K N hK hN (center p) (by norm_num at hc' ⊢; exact hc')
  have hd (z : ℂ) (hz : z ∈ rectangle) : ‖deriv riemannZeta z‖ ≤ 160000032 := by
    rw [rectangle_parameters.1] at hz
    have bound := derivative 9899999 1 z (by norm_num at hz ⊢; exact hz)
    convert bound using 1
    norm_num
  exact ⟨zeta_ball hc hs hball he hd hm, modulus_one_ball χ hc hs hball he hd hm⟩

end BallTrial

theorem solution (enclosure : ∀ (n k K N : ℕ), 1 ≤ K → 1 ≤ N →
    let margin : ℝ := 1 / ((k : ℝ) + 3)
    let left : ℝ := 1 / 2 + margin
    let bottom : ℝ := (100000 : ℝ) + n + margin
    let top : ℝ := (100000 : ℝ) + n + 1
    ∀ s ∈ Complex.reProdIm (Set.Icc left 1) (Set.Icc bottom top),
      ‖riemannZeta s - ZetaReflection.EMHigh.emFinite K s N‖ ≤
        ((((100002 + n + 2 * K : ℕ) : ℚ) ^ (2 * K + 1) /
          (3 * 6 ^ (2 * K) * (N : ℚ) ^ (2 * K)) : ℚ) : ℝ))
    (derivative : ∀ (n k : ℕ),
    let margin : ℝ := 1 / ((k : ℝ) + 3)
    let left : ℝ := 1 / 2 + margin
    let bottom : ℝ := (100000 : ℝ) + n + margin
    let top : ℝ := (100000 : ℝ) + n + 1
    ∀ s ∈ Complex.reProdIm (Set.Icc left 1) (Set.Icc bottom top),
      ‖deriv riemannZeta s‖ ≤ (16 : ℝ) * (100003 + n))
    (χ : DirichletCharacter ℂ 1) (K N : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (p : ℚ × ℚ) (r : ℚ) (s : ℂ) :
    let J : Set ℂ := reProdIm (Icc (3 / 4) 1) (Icc (9999999 + 1 / 4) 10000000)
    let c : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
    let e : ℚ := ((100002 + 9899999 + 2 * K : ℕ) : ℚ) ^ (2 * K + 1) / (3 * 6 ^ (2 * K) * (N : ℚ) ^ (2 * K))
    c ∈ J → s ∈ J → dist s c < (r : ℝ) →
      ((160000032 * r + e : ℚ) : ℝ) < ‖emFinite K c N‖ →
      riemannZeta s ≠ 0 ∧ χ.LFunction s ≠ 0 := by
  exact BallTrial.checked_certified_modulus_one enclosure derivative χ K N hK hN p r s
