-- Prove2me | Theorems.hex_13.hex_ce.Thm_RamanujanLostNotebook_PartI_entry_14_4_2
-- name    : RamanujanLostNotebook.PartI.entry_14_4_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:28.984796+00:00
-- url     : https://prove2.me/theorems/13ce415b-6124-4dc3-894f-5e568d775ee8
-- title:
--   Lower-endpoint integral for the Rogers–Ramanujan fraction
-- statement:
--   Differs from the printed source: Entry 14.4.2 (p.325) prints f(−q^(1/5)) in the integrand denominator. We use f(−t^(1/5)), matching (14.1.3), Lemma 14.4.3 and every integral in its proof. This correction is ours, not a cited published erratum. At q=0.2 the printed version gives 0.6180339887498948482 versus R(q)=0.6078498293966815319; the corrected version agrees beyond 38 digits (numerical evidence, not a proof). The independent pre-compile audit confirms the correction: R(q) minus the printed value is −0.01018415935321331629 at q=0.2 and −2.53941184539480448e−6 at q=0.55; corrected residuals are 1.02e−56 and zero, respectively (55-digit working precision; numerical evidence, not a proof).
--   For 0≤q<1 the finite continued fractions converge to R(q)=q^(1/5)H(q)/G(q), and R(q)=(√5−1)/2−√5/(1+((3+√5)/2)exp((1/√5)∫₀^q f(−t)⁵/f(−t^(1/5)) dt/t^(4/5))). The lower-endpoint integral is absolutely convergent; at q=0 both sides are 0.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Entry 14.4.2 (p.325) prints f(−q^(1/5)) in the integrand denominator. We use f(−t^(1/5)), matching (14.1.3), Lemma 14.4.3 and every integral in its proof. This correction is ours, not a cited published erratum. At q=0.2 the printed version gives 0.6180339887498948482 versus R(q)=0.6078498293966815319; the corrected version agrees beyond 38 digits (numerical evidence, not a proof). The independent pre-compile audit confirms the correction: R(q) minus the printed value is −0.01018415935321331629 at q=0.2 and −2.53941184539480448e−6 at q=0.55; corrected residuals are 1.02e−56 and zero, respectively (55-digit working precision; numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.4.2, p. 325.

import Mathlib
import Definitions.hex_fc.hex_b8.Def_RamanujanLostNotebook_PartI_ch14_ch14CFDen
import Definitions.hex_45.hex_38.Def_RamanujanLostNotebook_PartI_ch14_ch14R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_4_2 (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    (rrG (q : ℂ)).re ≠ 0 ∧
    Filter.Tendsto
      (fun N : ℕ =>
        Real.rpow q (1 / 5 : ℝ) / ch14CFDen q N 1)
      Filter.atTop (nhds (ch14R q)) ∧
    (∀ t : ℝ, t ∈ Set.Ioo 0 q →
      (eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re ≠ 0) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (eulerF (t : ℂ)).re ^ 5 /
          ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
            Real.rpow t (4 / 5 : ℝ)))
      (Set.Ioo 0 q) ∧
    ch14R q = (Real.sqrt 5 - 1) / 2 - Real.sqrt 5 /
      (1 + (3 + Real.sqrt 5) / 2 *
        Real.exp ((1 / Real.sqrt 5) *
          ∫ t in Set.Ioo 0 q,
            (eulerF (t : ℂ)).re ^ 5 /
              ((eulerF (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
                Real.rpow t (4 / 5 : ℝ)))) := by sorry
end RamanujanLostNotebook.PartI
