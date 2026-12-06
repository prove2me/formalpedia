-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_1_a2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:54:45.363385+00:00
-- url     : https://prove2.me/submissions/5edf2eb0-0578-4e2e-b752-db30e82b0c61

import Definitions.hex_f8.hex_31.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi3
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_53.hex_3c.Def_RNotes_PartI_Chapter07_Entry_7_3_1
import Definitions.hex_35.hex_4a.Def_RNotes_PartI_Chapter07_Entry_7_3_1_Coefficients
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_1_a2`

Title: Even coefficient a2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.1, p. 189, eq. (7.3.8).
Follows from: `RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients.coefficient_two` (`coefficient 2 = 1 / 108`, in module `RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients`, which this stub does not import yet; the imported module `RNotes.PartI.Chapter07.Entry_7_3_1` holds only the definitions). The same value is a conjunct of the statement def `RNotes.PartI.Chapter07.Entry_7_3_1.part01LiteralStatement`, which rnote proves only conditionally
(`RNotes.PartI.Chapter07.Entry_7_3_1_Proof.part01LiteralStatement_of_components`); use the unconditional coefficient theorem.
Difference: coefficient definitions differ in form only in the series: platform `ch07Coefficient 3 ch07Chi3 ν = 4 * Γ(ν) * ch07Zeta ν * ch07L 3 ch07Chi3 (ν+1) / (2π/√3)^(2ν+1)`, rnote `RNotes.PartI.Chapter07.Entry_7_3_1.coefficient ν = 4 * Γ(ν) * zetaAt ν * characterLAt (ν+1) / (2π/√3)^(2ν+1)`; the outer formula is identical.
Difference: zeta: platform `ch07Zeta s = ∑' n, 1/(n+1)^s`, rnote `zetaAt s = ∑' n, if n = 0 then 0 else 1/n^s`; equal by an index shift (unchecked in Lean; summable for s ≥ 2).
Difference: L-value: platform `ch07L 3 ch07Chi3 s` is a tsum over periods m of the block sum over residues r < 3 of `ch07Chi3 r / (3m+r)^s`; rnote `characterLAt s = ∑' n, if n = 0 then 0 else jacobiSym n 3 / n^s` is the ungrouped series with the Jacobi symbol. Relating them needs `ch07Chi3 n = jacobiSym n 3` and regrouping an absolutely summable series at s = 3 (unchecked).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter07.Entry_7_3_1

private lemma entry731a2_jacobi (n : ℕ) :
    (jacobiSym (n : ℤ) 3 : ℝ) = ch07Chi3 n := by
  have hml : jacobiSym (n : ℤ) 3 = jacobiSym ((n : ℤ) % 3) 3 :=
    jacobiSym.mod_left _ 3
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
      rw [jacobiSym.at_two (by decide)]
      decide
    rw [hml, hz, h2]
    simp [ch07Chi3, h]

private lemma entry731a2_zeta : ch07Zeta 2 = zetaAt 2 := by
  unfold ch07Zeta zetaAt
  calc
    (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) =
        (∑' n : ℕ, 1 / (n : ℝ) ^ 2) := by
      simpa using
        (Summable.sum_add_tsum_nat_add 1 hasSum_zeta_two.summable)
    _ = (∑' n : ℕ, if n = 0 then 0 else 1 / (n : ℝ) ^ 2) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0 <;> simp [hn]

private lemma entry731a2_L : ch07L 3 ch07Chi3 3 = characterLAt 3 := by
  let f : ℕ → ℝ := fun n =>
    if n = 0 then 0 else ch07Chi3 n / (n : ℝ) ^ 3
  have hchi (n : ℕ) : ‖ch07Chi3 n‖ ≤ 1 := by
    unfold ch07Chi3
    split_ifs <;> norm_num
  have hf : Summable f := by
    refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))).of_norm_bounded ?_
    intro n
    change ‖(if n = 0 then 0 else ch07Chi3 n / (n : ℝ) ^ 3)‖ ≤
      1 / (n : ℝ) ^ 3
    split_ifs with hn
    · subst n
      norm_num
    · have hd : ‖(n : ℝ) ^ 3‖ = (n : ℝ) ^ 3 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_div, hd]
      exact div_le_div_of_nonneg_right (hchi n) (by positivity)
  let e : ℕ × Fin 3 ≃ ℕ := (Nat.divModEquiv 3).symm
  have hg : Summable (f ∘ e) := e.summable_iff.mpr hf
  calc
    ch07L 3 ch07Chi3 3 = (∑' m : ℕ, ∑' r : Fin 3, (f ∘ e) (m, r)) := by
      unfold ch07L
      apply tsum_congr
      intro m
      rw [tsum_fintype, ch07LTerm, Finset.sum_range]
      apply Finset.sum_congr rfl
      intro r hr
      change
        (if 3 * m + (r : ℕ) = 0 then 0
          else ch07Chi3 (r : ℕ) / ((3 * m + (r : ℕ) : ℕ) : ℝ) ^ 3) =
        (if m * 3 + (r : ℕ) = 0 then 0
          else ch07Chi3 (m * 3 + (r : ℕ)) /
            ((m * 3 + (r : ℕ) : ℕ) : ℝ) ^ 3)
      rw [Nat.mul_comm m 3]
      have hmod : (3 * m + (r : ℕ)) % 3 = (r : ℕ) % 3 := by omega
      simp only [ch07Chi3, hmod]
    _ = (∑' p : ℕ × Fin 3, (f ∘ e) p) := hg.tsum_prod.symm
    _ = (∑' n : ℕ, f n) := e.tsum_eq f
    _ = characterLAt 3 := by
      unfold characterLAt
      apply tsum_congr
      intro n
      simp only [f, entry731a2_jacobi]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter07.Entry_7_3_1
theorem solution : ch07Coefficient 3 ch07Chi3 2 = (1 / 108 : ℝ) := by
  have h :=
    RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients.coefficient_two
  unfold ch07Coefficient
  have hL : ch07L 3 ch07Chi3 (2 + 1) = characterLAt (2 + 1) :=
    entry731a2_L
  rw [entry731a2_zeta, hL, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  exact h
