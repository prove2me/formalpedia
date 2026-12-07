-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_density_second_derivative
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T18:26:25.910196+00:00
-- url     : https://prove2.me/submissions/5487d723-eba7-47d2-9838-8cf19cd98843

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_7a.hex_72.Thm_QuantumLTF_Membership_Supplement_qht_wave_hasDerivAt
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral

open MeasureTheory QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private noncomputable def lower (j : ℕ) : ℝ := Real.sqrt j / 2
private noncomputable def upper (j : ℕ) : ℝ := -(Real.sqrt ((j : ℝ)+1) / 2)
private noncomputable def w := section5_hermite_wave

private theorem w_sq_integrable (j : ℕ) : Integrable (fun x => (w j x)^2) := by
  simpa only [w,pow_two] using section5_hermite_wave_integrable_product j j

private theorem w_sq_integral (j : ℕ) : (∫ x, (w j x)^2) = 1 := by
  simpa [w,pow_two] using
    (section5_wave_sum_product_integral (ι := Unit) (κ := Unit)
      (fun _ => 1) (fun _ => 1) (fun _ => j) (fun _ => j))

private theorem w_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (w j) (lower j*w (j-1) x + upper j*w (j+1) x) x := by
  have h := qht_wave_hasDerivAt j x
  have he : lower j*w (j-1) x + upper j*w (j+1) x =
      (Real.sqrt (j:ℝ)*w (j-1) x - Real.sqrt ((j:ℝ)+1)*w (j+1) x)/2 := by
    unfold lower upper
    ring
  rw [he]
  exact h

private theorem weight_sq_bound (j k : ℕ) (h : j ≤ k+1) :
    (lower j)^2 ≤ (k:ℝ)+2 ∧ (upper j)^2 ≤ (k:ℝ)+2 := by
  have h' : (j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast h
  have hl := Real.sq_sqrt (show 0 ≤ (j:ℝ) by positivity)
  have hu := Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity)
  unfold lower upper
  constructor <;> nlinarith

private theorem bounded_cross (K a b u v : ℝ) (hK : 0 ≤ K)
    (ha : a^2 ≤ K) (hb : b^2 ≤ K) :
    |2*u*(a*b*v)| ≤ K*(u^2+v^2) := by
  have hab : |a*b| ≤ K := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
  have huv : 2*|u*v| ≤ u^2+v^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|u|-|v|), sq_abs u, sq_abs v]
  calc
    _ = |a*b| * (2*|u*v|) := by rw [show 2*u*(a*b*v) = (a*b)*(2*(u*v)) by ring]; simp [abs_mul]
    _ ≤ K*(2*|u*v|) := mul_le_mul_of_nonneg_right hab (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left huv hK

private theorem bounded_sq (K a b u v : ℝ)
    (ha : a^2 ≤ K) (hb : b^2 ≤ K) :
    2*(a*u+b*v)^2 ≤ 4*K*(u^2+v^2) := by
  nlinarith [sq_nonneg (a*u-b*v), mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

theorem solution (k : ℕ) :
    ∃ (df ddf : ℝ → ℝ),
      (∀ x, HasDerivAt (fun t => (section5_hermite_wave k t)^2) (df x) x) ∧
      (∀ x, HasDerivAt df (ddf x) x) ∧ Continuous ddf ∧
      Integrable (fun x => |ddf x|) ∧
      (∫ x, |ddf x|) ≤ 16*((k : ℝ)+2) ∧
      (∫ x, (section5_hermite_wave k x)^2) = 1 := by
  let K : ℝ := (k:ℝ)+2
  let j := k-1
  let l := k+1
  let d (x : ℝ) := lower k*w j x+upper k*w l x
  let s (x : ℝ) := lower k*(lower j*w (j-1) x+upper j*w (j+1) x) +
    upper k*(lower l*w (l-1) x+upper l*w (l+1) x)
  let df (x : ℝ) := 2*w k x*d x
  let ddf (x : ℝ) := 2*(d x)^2+2*w k x*s x
  have hd (x : ℝ) : HasDerivAt (w k) (d x) x := w_deriv k x
  have hs (x : ℝ) : HasDerivAt d (s x) x := by
    simpa [d,s,Pi.add_def] using
      (((w_deriv j x).const_mul (lower k)).add ((w_deriv l x).const_mul (upper k)))
  let B (x : ℝ) := 4*K*(w j x^2+w l x^2) +
    K*(w k x^2+w (j-1) x^2) + K*(w k x^2+w (j+1) x^2) +
    K*(w k x^2+w (l-1) x^2) + K*(w k x^2+w (l+1) x^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hak,hbk⟩ := weight_sq_bound k k (by omega)
  obtain ⟨haj,hbj⟩ := weight_sq_bound j k (by dsimp [j]; omega)
  obtain ⟨hal,hbl⟩ := weight_sq_bound l k (le_refl _)
  have hB (x : ℝ) : |ddf x| ≤ B x := by
    have hsum : ddf x = 2*(d x)^2 + 2*w k x*(lower k*lower j*w (j-1) x) +
      2*w k x*(lower k*upper j*w (j+1) x) + 2*w k x*(upper k*lower l*w (l-1) x) +
      2*w k x*(upper k*upper l*w (l+1) x) := by dsimp [ddf,s]; ring
    rw [hsum]
    calc
      _ ≤ |2*(d x)^2| + |2*w k x*(lower k*lower j*w (j-1) x)| +
        |2*w k x*(lower k*upper j*w (j+1) x)| + |2*w k x*(upper k*lower l*w (l-1) x)| +
        |2*w k x*(upper k*upper l*w (l+1) x)| := by
          exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
            (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)) le_rfl)
      _ ≤ B x := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 2*(d x)^2)]
        exact add_le_add (add_le_add (add_le_add (add_le_add
          (bounded_sq K _ _ _ _ hak hbk) (bounded_cross K _ _ _ _ hK hak haj))
          (bounded_cross K _ _ _ _ hK hak hbj)) (bounded_cross K _ _ _ _ hK hbk hal))
          (bounded_cross K _ _ _ _ hK hbk hbl)
  have hp (i j : ℕ) (a : ℝ) : Integrable (fun x => a*(w i x^2+w j x^2)) :=
    ((w_sq_integrable i).add (w_sq_integrable j)).const_mul a
  have hBi : Integrable B :=
    ((((hp j l (4*K)).add (hp k (j-1) K)).add (hp k (j+1) K)).add
      (hp k (l-1) K)).add (hp k (l+1) K)
  have hddf : Continuous ddf := by
    have cw (i : ℕ) : Continuous (w i) := section5_hermite_wave_continuous i
    dsimp [ddf,d,s]
    fun_prop
  have hi : Integrable (fun x => |ddf x|) :=
    hBi.mono' hddf.abs.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hB x)
  refine ⟨df,ddf,?_,?_,hddf,hi,?_,w_sq_integral k⟩
  · intro x
    simpa [df,pow_one] using! (hd x).pow 2
  · intro x
    have he : ddf x = (2*d x)*d x + (2*w k x)*s x := by
      unfold ddf
      ring
    rw [he]
    change HasDerivAt (fun t => (2*w k t)*d t) _ x
    exact ((hd x).const_mul 2).mul (hs x)
  · refine (integral_mono hi hBi hB).trans_eq ?_
    have he (i j : ℕ) (a : ℝ) : (∫ x, a*(w i x^2+w j x^2)) = 2*a := by
      rw [integral_const_mul, integral_add (w_sq_integrable i) (w_sq_integrable j),
        w_sq_integral, w_sq_integral]
      ring
    have addI (g v : ℝ → ℝ) (hg : Integrable g) (hv : Integrable v) :
        (∫ x, g x+v x) = (∫ x, g x) + (∫ x, v x) :=
      integral_add hg hv
    let B₀ (x : ℝ) := 4*K*(w j x^2+w l x^2)
    let B₁ (x : ℝ) := K*(w k x^2+w (j-1) x^2)
    let B₂ (x : ℝ) := K*(w k x^2+w (j+1) x^2)
    let B₃ (x : ℝ) := K*(w k x^2+w (l-1) x^2)
    let B₄ (x : ℝ) := K*(w k x^2+w (l+1) x^2)
    have h₀ : Integrable B₀ := hp j l (4*K)
    have h₁ : Integrable B₁ := hp k _ K
    have h₂ : Integrable B₂ := hp k _ K
    have h₃ : Integrable B₃ := hp k _ K
    have h₄ : Integrable B₄ := hp k _ K
    change (∫ x, B₀ x+B₁ x+B₂ x+B₃ x+B₄ x) = _
    rw [addI (fun x => B₀ x+B₁ x+B₂ x+B₃ x) B₄ (((h₀.add h₁).add h₂).add h₃) h₄,
      addI (fun x => B₀ x+B₁ x+B₂ x) B₃ ((h₀.add h₁).add h₂) h₃,
      addI (fun x => B₀ x+B₁ x) B₂ (h₀.add h₁) h₂, addI B₀ B₁ h₀ h₁]
    simp only [B₀,B₁,B₂,B₃,B₄,he]
    unfold K
    ring
