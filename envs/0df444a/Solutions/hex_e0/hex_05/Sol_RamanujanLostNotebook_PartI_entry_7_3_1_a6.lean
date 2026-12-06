-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_1_a6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:55:48.743956+00:00
-- url     : https://prove2.me/submissions/be1a3060-28a2-43c2-b1eb-32c21ae5b66e

import Definitions.hex_f8.hex_31.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi3
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_53.hex_3c.Def_RNotes_PartI_Chapter07_Entry_7_3_1
import Definitions.hex_35.hex_4a.Def_RNotes_PartI_Chapter07_Entry_7_3_1_Coefficients
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_1_a6`

Title: Even coefficient a6.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.1, p. 189, eq. (7.3.8).
Follows from: `RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients.coefficient_six` (`coefficient 6 = 1 / 38880`, in module `RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients`, which this stub does not import yet; the imported module `RNotes.PartI.Chapter07.Entry_7_3_1` holds only the definitions). The same value is a conjunct of the statement def `RNotes.PartI.Chapter07.Entry_7_3_1.part01LiteralStatement`, which rnote proves only conditionally
(`RNotes.PartI.Chapter07.Entry_7_3_1_Proof.part01LiteralStatement_of_components`); use the unconditional coefficient theorem.
Difference: coefficient definitions differ in form only in the series: platform `ch07Coefficient 3 ch07Chi3 ν = 4 * Γ(ν) * ch07Zeta ν * ch07L 3 ch07Chi3 (ν+1) / (2π/√3)^(2ν+1)`, rnote `RNotes.PartI.Chapter07.Entry_7_3_1.coefficient ν = 4 * Γ(ν) * zetaAt ν * characterLAt (ν+1) / (2π/√3)^(2ν+1)`; the outer formula is identical.
Difference: zeta: platform `ch07Zeta s = ∑' n, 1/(n+1)^s`, rnote `zetaAt s = ∑' n, if n = 0 then 0 else 1/n^s`; equal by an index shift (unchecked in Lean; summable for s ≥ 2).
Difference: L-value: platform `ch07L 3 ch07Chi3 s` is a tsum over periods m of the block sum over residues r < 3 of `ch07Chi3 r / (3m+r)^s`; rnote `characterLAt s = ∑' n, if n = 0 then 0 else jacobiSym n 3 / n^s` is the ungrouped series with the Jacobi symbol. Relating them needs `ch07Chi3 n = jacobiSym n 3` and regrouping an absolutely summable series at s = 7 (unchecked).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private lemma entry731a6_jacobiSym_eq_chi3 (n : ℕ) :
    (jacobiSym (n : ℤ) 3 : ℝ) = ch07Chi3 n := by
  have hml : jacobiSym (n : ℤ) 3 = jacobiSym ((n : ℤ) % 3) 3 := jacobiSym.mod_left _ 3
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hz : (n : ℤ) % 3 = 0 := by omega
    rw [hml, hz, jacobiSym.zero_left (by norm_num)]
    simp [ch07Chi3, h]
  · have hz : (n : ℤ) % 3 = 1 := by omega
    rw [hml, hz, jacobiSym.one_left]
    simp [ch07Chi3, h]
  · have hz : (n : ℤ) % 3 = 2 := by omega
    have h2 : jacobiSym (2 : ℤ) 3 = -1 := by
      rw [jacobiSym.at_two (by decide)]; decide
    rw [hml, hz, h2]
    simp [ch07Chi3, h]

private theorem entry731a6_chi_period (m r : ℕ) :
    ch07Chi3 (3 * m + r) = ch07Chi3 r := by
  unfold ch07Chi3
  have h : (3 * m + r) % 3 = r % 3 := by omega
  rw [h]

private theorem entry731a6_zeta_bridge :
    ch07Zeta 6 = RNotes.PartI.Chapter07.Entry_7_3_1.zetaAt 6 := by
  let g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 6
  have hg : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have hzero : g 0 = 0 := by norm_num [g]
  have hshift : (∑' n : ℕ, g n) = ch07Zeta 6 := by
    calc
      _ = g 0 + (∑' n : ℕ, g (n + 1)) := hg.tsum_eq_zero_add
      _ = _ := by rw [hzero, zero_add] <;> rfl
  calc
    ch07Zeta 6 = ∑' n : ℕ, g n := hshift.symm
    _ = RNotes.PartI.Chapter07.Entry_7_3_1.zetaAt 6 := by
      unfold RNotes.PartI.Chapter07.Entry_7_3_1.zetaAt
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst n
        norm_num [g]
      · simp [g, hn]

private theorem entry731a6_L_bridge :
    ch07L 3 ch07Chi3 7 =
      RNotes.PartI.Chapter07.Entry_7_3_1.characterLAt 7 := by
  let f : ℕ → ℝ := fun n =>
    if n = 0 then 0 else ch07Chi3 n / (n : ℝ) ^ 7
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 7) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hf : Summable f := by
    apply hg.of_norm_bounded
    intro n
    by_cases hn : n = 0
    · subst n
      norm_num [f]
    · have hc : |ch07Chi3 n| ≤ 1 := by
        unfold ch07Chi3
        split_ifs <;> norm_num
      simp only [f, if_neg hn, norm_div, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      exact div_le_div_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg n) _)
  let e : ℕ × Fin 3 ≃ ℕ := (Nat.divModEquiv 3).symm
  have he : Summable (fun p : ℕ × Fin 3 => f (e p)) :=
    hf.comp_injective e.injective
  have hblock (m : ℕ) :
      ch07LTerm 3 ch07Chi3 7 m = ∑' r : Fin 3, f (e (m, r)) := by
    calc
      ch07LTerm 3 ch07Chi3 7 m =
          ∑ r ∈ Finset.range 3, f (3 * m + r) := by
        unfold ch07LTerm
        apply Finset.sum_congr rfl
        intro r hr
        simp only [f, entry731a6_chi_period]
      _ = ∑' r : Fin 3, f (e (m, r)) := by
        rw [tsum_fintype]
        change (∑ r ∈ Finset.range 3, f (3 * m + r)) =
          ∑ r : Fin 3, f (m * 3 + (r : ℕ))
        rw [Nat.mul_comm m 3]
        first
        | exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => f (3 * m + r))).symm
        | norm_num [Fin.sum_univ_succ, Finset.sum_range_succ] <;> ring
  unfold ch07L
  calc
    (∑' m : ℕ, ch07LTerm 3 ch07Chi3 7 m) =
        ∑' m : ℕ, ∑' r : Fin 3, f (e (m, r)) :=
      tsum_congr hblock
    _ = ∑' p : ℕ × Fin 3, f (e p) := he.tsum_prod.symm
    _ = ∑' n : ℕ, f n := e.tsum_eq f
    _ = RNotes.PartI.Chapter07.Entry_7_3_1.characterLAt 7 := by
      unfold RNotes.PartI.Chapter07.Entry_7_3_1.characterLAt
      apply tsum_congr
      intro n
      simp only [f, entry731a6_jacobiSym_eq_chi3]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution : ch07Coefficient 3 ch07Chi3 6 = (1 / 38880 : ℝ) := by
  calc
    ch07Coefficient 3 ch07Chi3 6 =
        RNotes.PartI.Chapter07.Entry_7_3_1.coefficient 6 := by
      unfold ch07Coefficient RNotes.PartI.Chapter07.Entry_7_3_1.coefficient
      change
        4 * Real.Gamma (6 : ℝ) * ch07Zeta 6 * ch07L 3 ch07Chi3 7 /
          (2 * Real.pi / Real.sqrt 3) ^ 13 =
        4 * Real.Gamma (6 : ℝ) * RNotes.PartI.Chapter07.Entry_7_3_1.zetaAt 6 *
          RNotes.PartI.Chapter07.Entry_7_3_1.characterLAt 7 /
            (2 * Real.pi / Real.sqrt 3) ^ 13
      rw [entry731a6_zeta_bridge, entry731a6_L_bridge]
    _ = 1 / 38880 :=
      RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients.coefficient_six
