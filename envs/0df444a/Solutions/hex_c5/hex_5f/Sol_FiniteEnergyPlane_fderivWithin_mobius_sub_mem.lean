-- Prove2me | solution 1 for FiniteEnergyPlane.fderivWithin_mobius_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:38:49.54729+00:00
-- url     : https://prove2.me/submissions/efde81a2-d671-4f54-9c93-6969baac22a9

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real ComplexConjugate

theorem fderivWithin_mobius_sub_mem_aux (c : ℂ) (hc : c ≠ 0) (k : ℤ) (a : ℂ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1))
    (hbc : ∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) :
    ∀ t : ℝ, ∃ s : ℝ,
      fderivWithin ℝ w (closedBall 0 1) (ccwLoop 1 t) (a - conj a * ccwLoop 1 t ^ 2) -
        (k : ℂ) * (a * conj (ccwLoop 1 t) - conj a * ccwLoop 1 t) * w (ccwLoop 1 t) =
        s • (c * ccwLoop 1 t ^ k) := by
  intro t
  set D : Set ℂ := closedBall 0 1 with hD
  -- the loop and its derivative
  have hθ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (((2 * π * s : ℝ) : ℂ) * Complex.I))
      (((2 * π : ℝ) : ℂ) * Complex.I) s := by
    intro s
    have := (((hasDerivAt_id s).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
    simpa using this
  have hloop : ∀ s : ℝ, ccwLoop 1 s = Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) := by
    intro s; simp [ccwLoop]
  have hγd : HasDerivAt (ccwLoop 1) ((2 * π : ℝ) • (Complex.I * ccwLoop 1 t)) t := by
    have h2 := (hθ t).cexp
    have hfun : ccwLoop 1 = fun s : ℝ => Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) := by
      funext s; exact hloop s
    rw [hfun]
    refine h2.congr_deriv ?_
    rw [Complex.real_smul]; push_cast; ring
  have hnorm : ∀ s : ℝ, ‖ccwLoop 1 s‖ = 1 := by
    intro s; rw [hloop, Complex.norm_exp_ofReal_mul_I]
  have hmem : ∀ s : ℝ, ccwLoop 1 s ∈ D := by
    intro s; rw [hD, mem_closedBall, dist_zero_right, hnorm]
  set γ := ccwLoop 1 t with hγ
  set L := fderivWithin ℝ w D γ with hL
  have hwD : HasFDerivWithinAt w L D γ :=
    ((hw.differentiableOn one_ne_zero) γ (hmem t)).hasFDerivWithinAt
  have hcomp : HasDerivAt (fun s => w (ccwLoop 1 s)) (L ((2 * π : ℝ) • (Complex.I * γ))) t :=
    hwD.comp_hasDerivAt t hγd (Eventually.of_forall hmem)
  -- the gauge factor `e^{-2πikt}`
  set E : ℝ → ℂ := fun s => Complex.exp (-((k : ℂ) * (((2 * π * s : ℝ) : ℂ) * Complex.I))) with hEdef
  have hEd : HasDerivAt E (E t * (-((k : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I)))) t := by
    have := (((hθ t).const_mul (k : ℂ)).neg).cexp
    simpa [hEdef] using this
  have hEγ : ∀ s : ℝ, E s * ccwLoop 1 s ^ k = 1 := by
    intro s
    rw [hloop, ← Complex.exp_int_mul, hEdef, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  -- `G = c̄ e^{-2πikt} w(γ)` is real
  set G : ℝ → ℂ := fun s => conj c * E s * w (ccwLoop 1 s) with hGdef
  have hGd : HasDerivAt G (conj c * (E t * (-((k : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I))) * w γ +
      E t * L ((2 * π : ℝ) • (Complex.I * γ)))) t := by
    have := (hEd.mul hcomp).const_mul (conj c)
    simpa [hGdef, mul_assoc] using this
  have hGre : ∀ s : ℝ, (G s).im = 0 := by
    intro s
    obtain ⟨r, hr⟩ := hbc s
    have : G s = (r : ℂ) * (conj c * c) * (E s * ccwLoop 1 s ^ k) := by
      simp only [hGdef, hr, Complex.real_smul]; ring
    rw [this, hEγ, Complex.conj_mul']
    simp only [mul_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have h0 : ((‖c‖ : ℂ) ^ 2).im = 0 := by exact_mod_cast Complex.ofReal_im (‖c‖ ^ 2)
    rw [h0, mul_zero]
  have hGim : (conj c * (E t * (-((k : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I))) * w γ +
      E t * L ((2 * π : ℝ) • (Complex.I * γ)))).im = 0 := by
    have h1 := (Complex.imCLM.hasFDerivAt (x := G t)).comp_hasDerivAt t hGd
    have h2 : (Complex.imCLM ∘ G) = fun _ => (0 : ℝ) := by
      funext s; simp [hGre s]
    rw [h2] at h1
    have := h1.unique (hasDerivAt_const t (0 : ℝ))
    simpa using this
  -- `X = L(iγ) - i k w(γ)` is a real multiple of `c γ^k`
  set X := L (Complex.I * γ) - Complex.I * (k : ℂ) * w γ with hXdef
  set Y := conj c * E t * X with hYdef
  have hYim : Y.im = 0 := by
    have hrel : conj c * (E t * (-((k : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I))) * w γ +
        E t * L ((2 * π : ℝ) • (Complex.I * γ))) = ((2 * π : ℝ) : ℂ) * Y := by
      rw [map_smul, Complex.real_smul, hYdef, hXdef]; ring
    rw [hrel] at hGim
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    simpa [Complex.mul_im, hπ] using hGim
  have hcc : (conj c * c : ℂ) ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) hc
  have hX : X = ((Y.re / Complex.normSq c : ℝ) : ℂ) * (c * γ ^ k) := by
    have hY : Y = (Y.re : ℂ) := by
      apply Complex.ext <;> simp [hYim]
    have hn : ((Complex.normSq c : ℝ) : ℂ) = conj c * c := by
      rw [Complex.conj_mul']; simp [Complex.normSq_eq_norm_sq]
    have hE1 : E t * γ ^ k = 1 := hEγ t
    have hn0 : ((Complex.normSq c : ℝ) : ℂ) ≠ 0 := by rw [hn]; exact hcc
    have key : (conj c * E t * X) * (c * γ ^ k) = (conj c * c) * X := by
      linear_combination (conj c * c * X) * hE1
    rw [Complex.ofReal_div, ← hY, hn, div_mul_eq_mul_div, eq_div_iff hcc, hYdef, key]
    ring
  -- the vector field and the zeroth-order term on the circle
  have hγc : γ * conj γ = 1 := by
    rw [Complex.mul_conj', hnorm t]; simp
  set ρ : ℂ := -Complex.I * (a * conj γ - conj a * γ) with hρdef
  have hρ : ((ρ.re : ℝ) : ℂ) = ρ := by
    apply Complex.ext
    · simp
    · simp [hρdef, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have hV : a - conj a * γ ^ 2 = (ρ.re : ℝ) • (Complex.I * γ) := by
    rw [Complex.real_smul, hρ, hρdef]
    linear_combination (-a) * hγc + (a * conj γ * γ - conj a * γ ^ 2) * Complex.I_sq
  have hq : (k : ℂ) * (a * conj γ - conj a * γ) = Complex.I * (k : ℂ) * ρ := by
    rw [hρdef]; linear_combination ((k : ℂ) * (a * conj γ - conj a * γ)) * Complex.I_sq
  refine ⟨ρ.re * (Y.re / Complex.normSq c), ?_⟩
  rw [hV, map_smul, hq, Complex.real_smul, Complex.real_smul, hρ]
  have : L (Complex.I * γ) = X + Complex.I * (k : ℂ) * w γ := by rw [hXdef]; ring
  rw [this, hX]
  push_cast
  rw [hρ]
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff ComplexConjugate

theorem solution (c : ℂ) (hc : c ≠ 0) (k : ℤ) (a : ℂ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1))
    (hbc : ∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) :
    ∀ t : ℝ, ∃ s : ℝ,
      fderivWithin ℝ w (closedBall 0 1) (ccwLoop 1 t) (a - conj a * ccwLoop 1 t ^ 2) -
        (k : ℂ) * (a * conj (ccwLoop 1 t) - conj a * ccwLoop 1 t) * w (ccwLoop 1 t) =
        s • (c * ccwLoop 1 t ^ k) :=
  fderivWithin_mobius_sub_mem_aux c hc k a w hw hbc
