-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_14_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:38.83361+00:00
-- url     : https://prove2.me/submissions/6416dfd0-6797-45c7-a2be-ece50b9ae892

import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_73.hex_3e.Def_RNotes_PartI_Chapter14_Entry_14_3_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_14_3_4`

Title: Two-point integral for the psi ratio at squared base.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.4, p. 316.
Follows from: only in part, from `RNotes.PartI.Chapter14.Entry_14_3_4.entry_14_3_4`. Proves the statement def RNotes.PartI.Chapter14.entry_14_3_4: exists F with F' = phi(q)^4/q and psi(-q)/psi(q^2) = q^(1/8) exp(-F(q)/8); the node's two-point form (ratio (q/q₀)^(1/8) exp(-(1/8) integral_{q₀}^q)) follows by FTC. Confidence medium-high.
Difference: the node states the identity between two points q and q₀ in (0,1); rnote proves an indefinite-integral form `∃ F : ℂ → ℂ, (∀ q, 0<q<1 → HasDerivAt F (integrand) q) ∧ ∀ q, 0<q<1 → LHS = exp(±F q / c)`, so the two-point form needs F(q) - F(q₀) = ∫_{q₀}^q (fundamental theorem of calculus, using continuity of the integrand on (0,1))
Difference: the node adds conjuncts absent from rnote: `(thetaPsi (q^2)).re ≠ 0` and `(thetaPsi (q₀^2)).re ≠ 0`, and `IntervalIntegrable` of phi(t)^4/t on q₀..q
Difference: the node writes `Real.rpow (q / q₀) (1/8)` where rnote has `Real.rpow q (1/8)` outside the exponential; the two agree for positive q, q₀ (rpow_div) after taking the difference of F values
Difference: the rnote statement is an equation in `ℂ` with `Complex.exp` of a complex interval integral and complex `phi`/`psi`; the node is real: `.re` of the theta values, `Real.exp`, and a real interval integral
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

private theorem e1434_phi (z : ℂ) :
    RNotes.PartI.Chapter14.phi z = thetaPhi z := by
  unfold RNotes.PartI.Chapter14.phi thetaPhi
  apply tsum_congr
  intro n
  have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq n with h | h
    · exact congrArg (fun x : ℤ => x ^ 2) h
    · calc
        n ^ 2 = (-((n.natAbs : ℤ))) ^ 2 :=
          congrArg (fun x : ℤ => x ^ 2) h
        _ = _ := neg_sq _
  rw [he, zpow_natCast]

private theorem e1434_psi (z : ℂ) :
    RNotes.PartI.Chapter14.psi z = thetaPsi z := rfl

private theorem e1434_phi_real (x : ℝ) :
    thetaPhi (x : ℂ) = ((thetaPhi (x : ℂ)).re : ℂ) := by
  have h : thetaPhi (x : ℂ) =
      Complex.ofReal (∑' n : ℤ, (x ^ (n.natAbs ^ 2) : ℝ)) := by
    simp only [thetaPhi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1434_psi_real (x : ℝ) :
    thetaPsi (x : ℂ) = ((thetaPsi (x : ℂ)).re : ℂ) := by
  have h : thetaPsi (x : ℂ) =
      Complex.ofReal (∑' n : ℕ, (x ^ (n * (n + 1) / 2) : ℝ)) := by
    simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem e1434_psi_neg_real (t : ℝ) :
    thetaPsi (-(t : ℂ)) = ((thetaPsi (-(t : ℂ))).re : ℂ) := by
  simpa only [Complex.ofReal_neg] using e1434_psi_real (-t)

private theorem e1434_psi_sq_real (t : ℝ) :
    thetaPsi ((t : ℂ) ^ 2) = ((thetaPsi ((t : ℂ) ^ 2)).re : ℂ) := by
  simpa only [Complex.ofReal_pow] using e1434_psi_real (t ^ (2 : ℕ))

private theorem e1434_geometric_int (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) := by
  have hs := summable_geometric_of_lt_one hr0 hr1
  apply Summable.of_nat_of_neg
  · simpa only [Int.natAbs_natCast] using hs
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hs

private theorem e1434_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : 1 ≤ n := by omega
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left n hn1

/-- The bilateral defining series is uniformly controlled by a geometric
majorant on the real interval, in either orientation. -/
private theorem e1434_phi_cont {a b r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ t ∈ Set.uIcc a b, 0 ≤ t ∧ t ≤ r) :
    ContinuousOn (fun t : ℝ => thetaPhi (t : ℂ)) (Set.uIcc a b) := by
  unfold thetaPhi
  apply continuousOn_tsum (u := fun n : ℤ => r ^ n.natAbs)
  · intro n
    exact (Complex.continuous_ofReal.pow (n.natAbs ^ 2)).continuousOn
  · exact e1434_geometric_int r hr0 hr1
  · intro n t ht
    have ht' := hb t ht
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    exact (pow_le_pow_left₀ ht'.1 ht'.2 _).trans
      (pow_le_pow_of_le_one hr0 hr1.le (e1434_le_sq n.natAbs))

/-- Pull the positive-real power quotient back through the embedding. -/
private theorem e1434_pow_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.ofReal (Real.rpow b (1 / 8 : ℝ)) *
        Complex.ofReal (Real.rpow (a / b) (1 / 8 : ℝ)) =
      Complex.ofReal (Real.rpow a (1 / 8 : ℝ)) := by
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hdiv : Real.rpow (a / b) (1 / 8 : ℝ) =
      Real.rpow a (1 / 8 : ℝ) / Real.rpow b (1 / 8 : ℝ) :=
    Real.div_rpow ha.le hb.le (1 / 8 : ℝ)
  rw [hdiv]
  have hn : Real.rpow b (1 / 8 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hb _).ne'
  field_simp [hn] <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q q₀ : ℝ) (h0 : 0 < q) (h1 : q < 1) (h00 : 0 < q₀) (h01 : q₀ < 1) :
    (thetaPsi ((q : ℂ) ^ 2)).re ≠ 0 ∧
    (thetaPsi ((q₀ : ℂ) ^ 2)).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPhi (t : ℂ)).re ^ 4 / t) MeasureTheory.volume q₀ q ∧
    (thetaPsi (-(q : ℂ))).re / (thetaPsi ((q : ℂ) ^ 2)).re =
      (thetaPsi (-(q₀ : ℂ))).re / (thetaPsi ((q₀ : ℂ) ^ 2)).re *
        Real.rpow (q / q₀) (1 / 8 : ℝ) *
        Real.exp (-(1 / 8 : ℝ) * ∫ t in q₀..q, (thetaPhi (t : ℂ)).re ^ 4 / t) := by
  let g : ℝ → ℝ := fun t => (thetaPhi (t : ℂ)).re ^ 4 / t
  let r : ℝ → ℝ := fun t =>
    (thetaPsi (-(t : ℂ))).re / (thetaPsi ((t : ℂ) ^ 2)).re
  let M : ℝ := max q₀ q
  have hM0 : 0 ≤ M := h00.le.trans (le_max_left q₀ q)
  have hM1 : M < 1 := max_lt_iff.mpr ⟨h01, h1⟩
  have hmem (t : ℝ) (ht : t ∈ Set.uIcc q₀ q) : 0 < t ∧ t ≤ M := by
    rcases Set.mem_uIcc.mp ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨h00.trans_le ha, hb.trans (le_max_right q₀ q)⟩
    · exact ⟨h0.trans_le ha, hb.trans (le_max_left q₀ q)⟩
  have hphiC : ContinuousOn (fun t : ℝ => thetaPhi (t : ℂ)) (Set.uIcc q₀ q) :=
    e1434_phi_cont hM0 hM1 (fun t ht => ⟨(hmem t ht).1.le, (hmem t ht).2⟩)
  have hgcont : ContinuousOn g (Set.uIcc q₀ q) := by
    dsimp only [g]
    exact ((Complex.continuous_re.comp_continuousOn' hphiC).pow 4).div
      continuous_id.continuousOn (fun t ht => (hmem t ht).1.ne')
  have hint : IntervalIntegrable g MeasureTheory.volume q₀ q :=
    hgcont.intervalIntegrable
  have hcint : IntervalIntegrable (fun t : ℝ => Complex.ofReal (g t))
      MeasureTheory.volume q₀ q :=
    (Complex.continuous_ofReal.comp_continuousOn' hgcont).intervalIntegrable
  have hgc (t : ℝ) :
      thetaPhi (t : ℂ) ^ 4 / (t : ℂ) = Complex.ofReal (g t) := by
    dsimp only [g]
    simp only [Complex.ofReal_div, Complex.ofReal_pow]
    rw [← e1434_phi_real t]

  -- Use the existing antiderivative and exponential identity.
  have hs := RNotes.PartI.Chapter14.Entry_14_3_4.entry_14_3_4
  unfold RNotes.PartI.Chapter14.entry_14_3_4 at hs
  obtain ⟨F, hF, hFexp⟩ := hs
  have hEq (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      thetaPsi (-(t : ℂ)) / thetaPsi ((t : ℂ) ^ 2) =
        Complex.ofReal (Real.rpow t (1 / 8 : ℝ)) *
          Complex.exp (-F (t : ℂ) / 8) := by
    simpa only [e1434_psi] using hFexp t ⟨ht0, ht1⟩
  have hnz (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      (thetaPsi ((t : ℂ) ^ 2)).re ≠ 0 := by
    intro h
    have hc : thetaPsi ((t : ℂ) ^ 2) = 0 := by
      rw [e1434_psi_sq_real t, h, Complex.ofReal_zero]
    have he := hEq t ht0 ht1
    rw [hc, div_zero] at he
    have hp : Complex.ofReal (Real.rpow t (1 / 8 : ℝ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht0 _).ne'
    exact (mul_ne_zero hp (Complex.exp_ne_zero _)) he.symm

  -- FTC for the restriction of the complex antiderivative to the real line.
  -- This does not assume that F is real-valued.
  have hderiv : ∀ t ∈ Set.uIcc q₀ q,
      HasDerivAt (fun x : ℝ => F (x : ℂ)) (Complex.ofReal (g t)) t := by
    intro t ht
    have ht' := hmem t ht
    have hd := (hF t ⟨ht'.1, ht'.2.trans_lt hM1⟩).comp_ofReal
    rw [e1434_phi, hgc t] at hd
    exact hd
  let J : ℝ := ∫ t in q₀..q, g t
  have hFTC : Complex.ofReal J = F (q : ℂ) - F (q₀ : ℂ) := by
    have hI :
        (∫ t in q₀..q, Complex.ofReal (g t)) =
          F (q : ℂ) - F (q₀ : ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcint
    rw [intervalIntegral.integral_ofReal] at hI
    exact hI

  have hr (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      Complex.ofReal (r t) =
        Complex.ofReal (Real.rpow t (1 / 8 : ℝ)) *
          Complex.exp (-F (t : ℂ) / 8) := by
    calc
      _ = thetaPsi (-(t : ℂ)) / thetaPsi ((t : ℂ) ^ 2) := by
        dsimp only [r]
        rw [Complex.ofReal_div, ← e1434_psi_neg_real t, ← e1434_psi_sq_real t]
      _ = _ := hEq t ht0 ht1
  have harg : Complex.ofReal (-(1 / 8 : ℝ) * J) =
      -(F (q : ℂ) - F (q₀ : ℂ)) / 8 := by
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, hFTC]
    ring
  have hexp :
      Complex.exp (-F (q₀ : ℂ) / 8) *
          Complex.exp (Complex.ofReal (-(1 / 8 : ℝ) * J)) =
        Complex.exp (-F (q : ℂ) / 8) := by
    rw [← Complex.exp_add, harg]
    congr 1
    ring

  refine ⟨hnz q h0 h1, hnz q₀ h00 h01, hint, ?_⟩
  change r q = r q₀ * Real.rpow (q / q₀) (1 / 8 : ℝ) *
    Real.exp (-(1 / 8 : ℝ) * J)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hr q h0 h1, hr q₀ h00 h01]
  symm
  calc
    _ = (Complex.ofReal (Real.rpow q₀ (1 / 8 : ℝ)) *
          Complex.ofReal (Real.rpow (q / q₀) (1 / 8 : ℝ))) *
        (Complex.exp (-F (q₀ : ℂ) / 8) *
          Complex.exp (Complex.ofReal (-(1 / 8 : ℝ) * J))) := by ac_rfl
    _ = _ := by rw [e1434_pow_ratio q q₀ h0 h00, hexp]
