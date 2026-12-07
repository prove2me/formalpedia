-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:18:28.169805+00:00
-- url     : https://prove2.me/submissions/de439f37-1006-4e0b-a09e-4e9419c184b0

import Definitions.hex_98.hex_94.Def_RamanujanLostNotebook_PartI_ch02_ch02K
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_48.hex_2b.Def_RNotes_PartI_Chapter02_Entry_2_6_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_2_a`

Title: Rogers-Ramanujan k-parameter relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.16).
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_6_2.part01` (`R q = k q ^ (1/5) * ((1 - k q)/(1 + k q)) ^ (2/5)`; via `RNotes.PartI.Chapter02.T1RRAnalytic.part01`); statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: platform `ch02RReal q` is the real part of `q^(1/5) * rrH q / rrG q`; rnote `RNotes.PartI.Chapter02.R q` is the `limUnder` of the approximants `rrApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of `rrG`/`rrH` with rnote `G`/`H` (unchecked).
Difference: platform `ch02K q = ch02RReal q * ch02RReal (q ^ 2) ^ 2` versus rnote `RNotes.PartI.Chapter02.Entry_2_6_2.k q = R q * R (q ^ 2) ^ 2` (same shape; differs only through the definition of R).
Difference: extra conjuncts `rrG q ≠ 0`, `rrG (q ^ 2) ≠ 0`, `1 + k ≠ 0`, `0 ≤ k`, `0 ≤ (1 - k)/(1 + k)`; rnote has `RNotes.PartI.Chapter02.T1RRAnalytic.k_pos`, `T1RRAnalytic.k_lt_one`.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem p262a_poch (w : ℂ) (n : ℕ) :
    qPoch w w n = RNotes.Upstream.finiteQPochhammer w n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer,
        RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ j ∈ Finset.range (n + 1), (1 - w * w ^ j)) =
        RNotes.Upstream.finiteQPochhammer w n * (1 - w ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch w w n * (1 - w * w ^ n) = _
      rw [ih, pow_succ, mul_comm (w ^ n) w]

private theorem p262a_G (w : ℂ) : rrG w = RNotes.PartI.Chapter03.G w := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p262a_poch, pow_two]

private theorem p262a_H (w : ℂ) : rrH w = RNotes.PartI.Chapter03.H w := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [p262a_poch, show n ^ 2 + n = n * (n + 1) by ring]

private theorem p262a_G_ne (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    rrG (x : ℂ) ≠ 0 := by
  rw [p262a_G]
  apply RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx1

private theorem p262a_R (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch02RReal x = RNotes.PartI.Chapter02.R x := by
  have ha : |x| < 1 := by
    simpa only [abs_of_pos hx0] using hx1
  unfold ch02RReal ch02R
  rw [p262a_H, p262a_G, mul_div_assoc,
    RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit x ha,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit x hx0 hx1).symm

private theorem p262a_K (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch02K x = RNotes.PartI.Chapter02.Entry_2_6_2.k x := by
  have hx20 : 0 < x ^ 2 := pow_pos hx0 2
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
  unfold ch02K RNotes.PartI.Chapter02.Entry_2_6_2.k
  rw [p262a_R x hx0 hx1, p262a_R (x ^ 2) hx20 hx21]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (rrG ((q : ℂ))) ≠ 0 ∧
    (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧
    ((1 + ch02K (q))) ≠ 0 ∧
    0 ≤ (ch02K (q)) ∧
    0 ≤ (((1 - ch02K (q)) / (1 + ch02K (q)))) ∧
    ch02RReal (q) =
      (Real.rpow (ch02K (q)) ((1 / 5)) * Real.rpow (((1 - ch02K (q)) / (1 + ch02K (q)))) ((2 / 5))) := by
  have hq20 : 0 < q ^ 2 := pow_pos hq0 2
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hG := p262a_G_ne q hq0 hq1
  have hG2 := p262a_G_ne (q ^ 2) hq20 hq21
  have hK := p262a_K q hq0 hq1
  have hk0 : 0 < ch02K q := by
    rw [hK]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : ch02K q < 1 := by
    rw [hK]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q hq0 hq1
  have hplus : 0 < 1 + ch02K q := by linarith
  refine ⟨hG, ?_, hplus.ne', hk0.le,
    div_nonneg (sub_nonneg.mpr hk1.le) hplus.le, ?_⟩
  · simpa only [Complex.ofReal_pow] using hG2
  · rw [p262a_R q hq0 hq1, hK]
    exact RNotes.PartI.Chapter02.Entry_2_6_2.part01 q hq0 hq1
