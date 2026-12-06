-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_8_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:41:46.986362+00:00
-- url     : https://prove2.me/submissions/353120f6-158f-4188-b96f-b4c7b60962a6

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c7.hex_16.Def_RamanujanLostNotebook_PartI_ch15_ch15V14
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_b0.hex_52.Def_RNotes_PartI_Chapter15_Entry_15_8_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_8_1`

Title: Order-fourteen incomplete elliptic integral.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.8.1, p. 359, eq. (15.8.14); display p.360.
Follows from: `RNotes.PartI.Chapter15.Entry_15_8_1.entry_15_8_1`. Proves the statement def `RNotes.PartI.Chapter15.entry_15_8_1` ((15.8.14) as corrected: lower endpoint arccos(c(1+v)/(1-v)), prefactor 1/sqrt(8 sqrt2), c = sqrt(13+16 sqrt2)/7, m = (16 sqrt2 - 13)/(32 sqrt2)). Same integrand and RHS as the node. Confidence high.
Difference: The node adds an `IntervalIntegrable` conjunct for `fun t => ch15F t * ch15F (t^2) * ch15F (t^7) * ch15F (t^14)` on 0..q; rnote states only the equation, so integrability must be reproved (the integrand is continuous on [0,q], q < 1).
Difference: Domain: rnote hypothesis is `domain q ∧ q ≤ exp(-2π/√14)` (closed at the Fricke fixed nome); the node has the strict `0 < q < exp(-2π/√14)`; the rnote hypothesis is weaker, so it covers the node.
Difference: rnote `f`, `E`, `v14` (v14 q = q * rpow (f q * f (q^14) / (f (q^2) * f (q^7))) 4) versus platform `ch15F`, `ch15Elliptic`, `ch15V14`; `1 * (∫ ...)` in the node versus a plain integral in rnote. The platform definitions `ch15Elliptic`, `ch15Epsilon`, `ch15G`, `ch15V*`, `ch15W15` are not vendored under p2m/Definitions, so their formulas were compared only through the node's natural-language text.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 14)) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 2) * ch15F (t ^ 7) * ch15F (t ^ 14)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 2) * ch15F (t ^ 7) * ch15F (t ^ 14)) = 1 / Real.sqrt (8 * Real.sqrt 2) *
      ch15Elliptic ((16 * Real.sqrt 2 - 13) / (32 * Real.sqrt 2))
        (Real.arccos ((Real.sqrt (13 + 16 * Real.sqrt 2) / 7) * (1 + ch15V14 q) / (1 - ch15V14 q)))
        (Real.arccos (Real.sqrt (13 + 16 * Real.sqrt 2) / 7)) := by
  have hqLt : q < 1 :=
    hq1.trans RNotes.PartI.Chapter15.Entry_15_8_1.qStar_lt_one
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc hq0.le
    intro t ht
    have ht1 : t < 1 := ht.2.trans_lt hqLt
    have hcont (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
        ContinuousAt ch15F s := by
      have hn : ‖(s : ℂ)‖ < 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
      exact (RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn).real_of_complex.continuousAt
    have hp (n : ℕ) (hn : 0 < n) :
        ContinuousAt (fun y : ℝ => ch15F (y ^ n)) t :=
      ContinuousAt.comp' (f := fun y : ℝ => y ^ n) (x := t)
        (hcont (t ^ n) (pow_nonneg ht.1 _) (pow_lt_one₀ ht.1 ht1 hn.ne'))
        (continuousAt_id.pow n)
    exact ((((hcont t ht.1 ht1).mul (hp 2 (by decide))).mul
      (hp 7 (by decide))).mul (hp 14 (by decide))).continuousWithinAt
  · have hv : ch15V14 q = RNotes.PartI.Chapter15.v14 q := by
      change RNotes.PartI.Chapter15.Entry_15_8_1.vNat q = _
      exact RNotes.PartI.Chapter15.Entry_15_8_1.vNat_eq q
    have h := RNotes.PartI.Chapter15.Entry_15_8_1.entry_15_8_1 q
    unfold RNotes.PartI.Chapter15.entry_15_8_1 at h
    have he := h ⟨⟨hq0, hqLt⟩, hq1.le⟩
    rw [one_mul, hv]
    exact he
