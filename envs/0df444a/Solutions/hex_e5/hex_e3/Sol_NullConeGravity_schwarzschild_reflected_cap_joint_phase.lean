-- Prove2me | solution 1 for NullConeGravity.schwarzschild_reflected_cap_joint_phase
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:54:30.833182+00:00
-- url     : https://prove2.me/submissions/9622d0f0-f25d-4e8a-b92f-fc49bbcc48b2

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Theorems.hex_6e.hex_77.Thm_NullConeGravity_schwarzschild_static_cap_joint_boost
import Theorems.hex_28.hex_aa.Thm_NullConeGravity_schwarzschild_static_cap_joint_primitive
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneralRelativity GeneralRelativity.Schwarzschild MeasureTheory Set
open scoped BigOperators

private theorem diagonal_entry (S : SchwarzschildSpacetime) (z : Fin 4 → ℝ) (i j : Fin 4) :
    S.toCoordinateMetric.g z i j =
      if i = j then
        if i = 0 then -(S.metricFn (z 1))
        else if i = 1 then (S.metricFn (z 1))⁻¹
        else if i = 2 then (z 1)^2
        else (z 1)^2 * Real.sin (z 2)^2
      else 0 := rfl

private theorem schwarzschild_pairing (S : SchwarzschildSpacetime) (z a b : Fin 4 → ℝ) :
    (∑ i, ∑ j, S.toCoordinateMetric.g z i j * a i * b j) =
      -(S.metricFn (z 1)) * a 0 * b 0 + (S.metricFn (z 1))⁻¹ * a 1 * b 1 +
        (z 1)^2 * a 2 * b 2 + ((z 1)^2 * Real.sin (z 2)^2) * a 3 * b 3 := by
  calc
    _ = ∑ i, S.toCoordinateMetric.g z i i * a i * b i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [diagonal_entry, ite_mul]
    _ = _ := by
      rw [Fin.sum_univ_four]
      simp (disch := decide) [diagonal_entry]

private theorem outgoing_cap_frame (S : SchwarzschildSpacetime) (T θ φ r : ℝ)
    (hM : 0 ≤ S.M) (hext : 2 * S.M < r) (hθ : Real.sin θ ≠ 0) :
    let z : Fin 4 → ℝ := ![T, r, θ, φ]
    let K : Fin 4 → ℝ := ![(S.metricFn r)⁻¹, 1, 0, 0]
    let n : Fin 4 → ℝ := ![(Real.sqrt (S.metricFn r))⁻¹, 0, 0, 0]
    let g := fun p v w : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g p i j * v i * w j
    (0 < n 0 ∧ g z n n = -1 ∧ ∀ w : Fin 4 → ℝ, w 0 = 0 → g z n w = 0) ∧
    (0 < K 0 ∧ S.metricFn r * K 0 = 1 ∧ K 1 = 1 ∧ g z K K = 0) := by
  have hr : 0 < r := by linarith
  have hhalf : (1 / 2 : ℝ) * (2 * r) = r := by ring
  have hstart : 2 * r * (1 / 2 : ℝ) - r = 0 := by ring
  have cap := NullConeGravity.schwarzschild_static_cap_joint_boost
    S (2 * r) (1 / 2) T θ φ hM (by positivity) (by norm_num) (by norm_num)
    (by rwa [hhalf]) hθ
  have hmem : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := by constructor <;> norm_num
  have h := cap (1 / 2) hmem
  have hn := (h.2.2.1 _).mpr rfl
  simpa only [hhalf, hstart, add_zero, add_sub_cancel_right] using (And.intro hn h.2.1)

/-- The scalar round Schwarzschild joint term changes sign under the reflected
cap with its affine parameter reversed to the future. The geometric joint
phases then form a conjugate pair. -/
theorem solution (S : SchwarzschildSpacetime) (T θ φ G orientation a b : ℝ)
    (hM : 0 ≤ S.M) (hθ : Real.sin θ ≠ 0) (hG : 0 < G)
    (ha : 2 * S.M < a) (hb : 2 * S.M < b) :
    let f := S.metricFn
    let reflect := fun (z : Fin 4 → ℝ) (i : Fin 4) => if i = 0 then 2 * T - z i else z i
    let push := fun (v : Fin 4 → ℝ) (i : Fin 4) => if i = 0 then -v i else v i
    let g := fun z v w : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g z i j * v i * w j
    let z := fun r : ℝ => ![T, r, θ, φ]
    let K := fun r : ℝ => ![(f r)⁻¹, 1, 0, 0]
    let n := fun r : ℝ => ![(Real.sqrt (f r))⁻¹, 0, 0, 0]
    let Kref := fun r : ℝ => fun i => -push (K r) i
    let nref := fun r : ℝ => fun i => -push (n r) i
    let orientationRef := fun r : ℝ => push (fun i => orientation * n r i) 0 / nref r 0
    let L := fun r : ℝ => Real.log (-g (z r) (n r) (K r))
    let Lref := fun r : ℝ => Real.log (-g (reflect (z r)) (nref r) (Kref r))
    let charge := fun r : ℝ => r^2 / (2 * G)
    let joint := fun r : ℝ => -orientation * L r * deriv charge r
    let jointRef := fun r : ℝ => -orientationRef r * Lref r * deriv charge r
    let action := ∫ r in a..b, joint r
    let actionRef := ∫ r in a..b, jointRef r
    let F := fun r : ℝ => r^2 / 2 * Real.log (f r) - S.M * r -
      2 * S.M^2 * Real.log (r - 2 * S.M)
    let phase := fun ℏ J : ℝ => Complex.exp (Complex.I * ((J / ℏ : ℝ) : ℂ))
    (∀ p, reflect (reflect p) = p) ∧
    (∀ p v w, g (reflect p) (push v) (push w) = g p v w) ∧
    (∀ (curve : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (s : ℝ),
      (∀ i, HasDerivAt (fun u => curve u i) (v i) (-s)) →
      ∀ i, HasDerivAt (fun u => reflect (curve (-u)) i) (-push v i) s) ∧
    (∀ r > 2 * S.M,
      (0 < nref r 0 ∧ g (reflect (z r)) (nref r) (nref r) = -1 ∧
        ∀ w : Fin 4 → ℝ, w 0 = 0 → g (reflect (z r)) (nref r) w = 0) ∧
      (0 < Kref r 0 ∧ f r * Kref r 0 = 1 ∧ Kref r 1 = -1 ∧
        g (reflect (z r)) (Kref r) (Kref r) = 0) ∧
      orientationRef r = -orientation ∧ Lref r = L r) ∧
    action = orientation / (2 * G) * (F b - F a) ∧
    actionRef = -action ∧
    (∀ ℏ > 0, phase ℏ actionRef = (starRingEnd ℂ) (phase ℏ action) ∧
      phase ℏ action * phase ℏ actionRef = 1) := by
  intro f reflect push g z K n Kref nref orientationRef L Lref charge joint jointRef
    action actionRef F phase
  have hinvolutive (p : Fin 4 → ℝ) : reflect (reflect p) = p := by
    funext i
    by_cases hi : i = 0
    · subst i
      change 2 * T - (2 * T - p 0) = p 0
      ring
    · simp [reflect, hi]
  have hisometry (p v w : Fin 4 → ℝ) :
      g (reflect p) (push v) (push w) = g p v w := by
    dsimp only [g]
    rw [schwarzschild_pairing, schwarzschild_pairing]
    simp (disch := decide) [reflect, push]
  have hneg_pair (p v w : Fin 4 → ℝ) :
      g p (fun i => -v i) (fun i => -w i) = g p v w := by
    dsimp only [g]
    rw [schwarzschild_pairing, schwarzschild_pairing]
    simp
  have haffine (curve : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (s : ℝ)
      (hcurve : ∀ i, HasDerivAt (fun u => curve u i) (v i) (-s)) (i : Fin 4) :
      HasDerivAt (fun u => reflect (curve (-u)) i) (-push v i) s := by
    have h := (hcurve i).comp s (hasDerivAt_id s).neg
    by_cases hi : i = 0
    · simpa [reflect, push, hi, Function.comp_def] using h.const_sub (2 * T)
    · simpa [reflect, push, hi, Function.comp_def] using h
  have hsame_cap (r : ℝ) : reflect (z r) = z r := by
    funext i
    by_cases hi : i = 0
    · subst i
      change 2 * T - T = T
      ring
    · simp [reflect, hi]
  have hsame_normal (r : ℝ) : nref r = n r := by
    funext i
    fin_cases i <;> norm_num [nref, push, n]
  have hlocal (r : ℝ) (hr : 2 * S.M < r) :
      (0 < nref r 0 ∧ g (reflect (z r)) (nref r) (nref r) = -1 ∧
        ∀ w : Fin 4 → ℝ, w 0 = 0 → g (reflect (z r)) (nref r) w = 0) ∧
      (0 < Kref r 0 ∧ f r * Kref r 0 = 1 ∧ Kref r 1 = -1 ∧
        g (reflect (z r)) (Kref r) (Kref r) = 0) ∧
      orientationRef r = -orientation ∧ Lref r = L r := by
    obtain ⟨hn, hk⟩ := outgoing_cap_frame S T θ φ r hM hr hθ
    have hn0 : 0 < n r 0 := hn.1
    have hnormal :
        0 < nref r 0 ∧ g (reflect (z r)) (nref r) (nref r) = -1 ∧
          ∀ w : Fin 4 → ℝ, w 0 = 0 → g (reflect (z r)) (nref r) w = 0 := by
      rw [hsame_normal r, hsame_cap r]
      exact hn
    have htime : Kref r 0 = K r 0 := by simp [Kref, push]
    have hnull : g (reflect (z r)) (Kref r) (Kref r) = 0 := by
      dsimp only [Kref]
      rw [hneg_pair, hisometry]
      exact hk.2.2.2
    have hslope : Kref r 1 = -1 := by norm_num [Kref, push, K]
    have horientation : orientationRef r = -orientation := by
      change -(orientation * n r 0) / nref r 0 = -orientation
      rw [hsame_normal r, ← neg_mul]
      exact mul_div_cancel_right₀ _ hn0.ne'
    have hboost : Lref r = L r := by
      dsimp only [Lref, L, nref, Kref]
      rw [hneg_pair, hisometry]
    exact ⟨hnormal, ⟨htime ▸ hk.1, htime ▸ hk.2.1, hslope, hnull⟩, horientation, hboost⟩
  have hjoint (r : ℝ) (hr : r ∈ uIcc a b) : jointRef r = -joint r := by
    have hext : 2 * S.M < r := (lt_min ha hb).trans_le hr.1
    obtain ⟨_, _, hsign, hlog⟩ := hlocal r hext
    change -orientationRef r * Lref r * deriv charge r =
      -(-orientation * L r * deriv charge r)
    rw [hsign, hlog]
    ring
  have haction : action = orientation / (2 * G) * (F b - F a) :=
    (NullConeGravity.schwarzschild_static_cap_joint_primitive
      S T θ φ G orientation a b hM hθ hG ha hb).2
  have hreflected : actionRef = -action := by
    change (∫ r in a..b, jointRef r) = -(∫ r in a..b, joint r)
    rw [intervalIntegral.integral_congr hjoint, intervalIntegral.integral_neg]
  refine ⟨hinvolutive, hisometry, haffine, hlocal, haction, hreflected, ?_⟩
  intro ℏ _
  constructor
  · rw [hreflected]
    change Complex.exp (Complex.I * ((-action / ℏ : ℝ) : ℂ)) =
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((action / ℏ : ℝ) : ℂ)))
    rw [← Complex.exp_conj]
    simp [neg_div]
  · rw [hreflected]
    change Complex.exp (Complex.I * ((action / ℏ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-action / ℏ : ℝ) : ℂ)) = 1
    rw [← Complex.exp_add]
    simp [neg_div]

#print axioms solution
