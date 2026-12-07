-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_7_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:09:46.339683+00:00
-- url     : https://prove2.me/submissions/a24e5018-67b2-4e9e-820d-e830bf2b6152

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_8b.hex_f7.Def_RamanujanLostNotebook_PartI_ch15_ch15W15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_5f.hex_43.Def_RNotes_PartI_Chapter15_Entry_15_7_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_7_2`

Title: Alternative order-fifteen parameter.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.7.2, p. 356, eq. (15.7.31).
Follows from: `RNotes.PartI.Chapter15.Entry_15_7_2.entry_15_7_2`. Proves the statement def `RNotes.PartI.Chapter15.entry_15_7_2` ((15.7.31): same integral of f(t)f(t^3)f(t^5)f(t^15), E(9/25; 2 arctan((1-3v)/(sqrt5(1+3v))), 2 arctan(1/sqrt5))/5, 0<q<1, v = q (f(q^3)f(q^15)/(f(q)f(q^5)))^2 = `v15b`). Confidence medium-high (the W15 definition is not vendored; matched through the book formula in rnote's statement layer).
Difference: The node adds an `IntervalIntegrable` conjunct for `fun t => ch15F t * ch15F (t^3) * ch15F (t^5) * ch15F (t^15)` on 0..q; the rnote statement is a bare equation of interval integrals (integrability is only used inside the module through private lemmas such as `W_cont`), so the conjunct must be reproved.
Difference: The node writes `1 * (∫ ...)`; rnote has `∫ ... = (1/5) * E (9/25) ...`: harmless factor 1.
Difference: rnote uses its Chapter 15 layer `f`, `E`, `v15b` (v15b q = q * rpow (f (q^3) * f (q^15) / (f q * f (q^5))) 2); the node uses platform `ch15F`, `ch15Elliptic`, `ch15W15`. `ch15F` and `f` are both the real part of the Euler product (cast placement only); E is the same interval integral of 1/sqrt(1 - m sin^2). The platform definitions `ch15Elliptic`, `ch15Epsilon`, `ch15G`, `ch15V*`, `ch15W15` are not vendored under p2m/Definitions, so their formulas were
compared only through the node's natural-language text.
Difference: Domain: rnote hypothesis is `domain q` (0 < q < 1), same as the node.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter15 (f)
open RNotes.PartI.Chapter02.ProductDerivative
open Set intervalIntegral

private theorem ch15F_eq_f_1572 :
    ch15F = f := rfl

private theorem ch15Elliptic_eq_E_1572 :
    ch15Elliptic = RNotes.PartI.Chapter15.E := rfl

private theorem ch15W15_eq_v15b_1572 (q : ℝ) :
    ch15W15 q = RNotes.PartI.Chapter15.v15b q := by
  unfold ch15W15 RNotes.PartI.Chapter15.v15b
  rw [ch15F_eq_f_1572]
  exact congrArg (fun x : ℝ => q * x) (Real.rpow_two _).symm

-- Reproduce only the closed-endpoint Euler differentiability lemmas from
-- the existing Chapter 15 proof, since those lemmas are private there.
private theorem f_diff_1572 {q : ℝ} (hq : |q| < 1) : DifferentiableAt ℝ f q := by
  have hd := hasDerivAt_movingProduct 1 1 (by decide) (by decide)
    (q := (q:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs] using hq)
  have hh : HasDerivAt f
      (-movingProduct 1 1 (q:ℂ)*movingLambertSum 1 1 (q:ℂ)).re q := by
    simpa only [movingProduct,pow_one,f] using! hd.real_of_complex
  exact hh.differentiableAt

private theorem f_pow_diff_1572 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : DifferentiableAt ℝ (fun x : ℝ => f (x^n)) q := by
  have hd : |q^n| < 1 := by rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_lt_one₀ h0 h1 hn
  exact (f_diff_1572 hd).comp q (differentiableAt_id.pow n)

private theorem product_integrable_1572 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => f t * f (t^3) * f (t^5) * f (t^15))
      volume 0 q := by
  have hW : ContinuousOn
      (fun t : ℝ => f t * f (t^3) * f (t^5) * f (t^15)) (Icc (0:ℝ) q) := by
    intro t ht
    have h0 : 0 ≤ t := ht.1
    have h1 : t < 1 := ht.2.trans_lt hq1
    have h1' := (f_diff_1572 (q := t) (by simpa [abs_of_nonneg h0] using h1)).continuousAt
    have h3 := (f_pow_diff_1572 h0 h1 3 (by decide)).continuousAt
    have h5 := (f_pow_diff_1572 h0 h1 5 (by decide)).continuousAt
    have h15 := (f_pow_diff_1572 h0 h1 15 (by decide)).continuousAt
    exact (((h1'.mul h3).mul h5).mul h15).continuousWithinAt
  exact hW.intervalIntegrable_of_Icc hq0

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter15 (f)
open RNotes.PartI.Chapter02.ProductDerivative
open Set intervalIntegral
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) = (1 / 5 : ℝ) * ch15Elliptic (9 / 25 : ℝ)
      (2 * Real.arctan ((1 - 3 * ch15W15 q) / (Real.sqrt 5 * (1 + 3 * ch15W15 q))))
      (2 * Real.arctan (1 / Real.sqrt 5)) := by
  rw [ch15F_eq_f_1572, ch15W15_eq_v15b_1572 q, ch15Elliptic_eq_E_1572]
  refine ⟨product_integrable_1572 q hq0.le hq1, ?_⟩
  rw [one_mul]
  have h := RNotes.PartI.Chapter15.Entry_15_7_2.entry_15_7_2 q
  unfold RNotes.PartI.Chapter15.entry_15_7_2 at h
  exact h ⟨hq0, hq1⟩
