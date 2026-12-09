-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_7_3_1_s7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:12:06.794398+00:00
-- url     : https://prove2.me/submissions/087aa4a0-1c22-42a4-a0ce-38a1c05b8a5b

import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_35.hex_4a.Def_RNotes_PartI_Chapter07_Entry_7_3_1_Coefficients
import Definitions.hex_b3.hex_24.Def_RNotes_P2M_PartI_lemma_7_3_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_7_3_1_s7`

Title: Odd-character L-value at 7.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Lemma 7.3.1, p. 187, unnumbered display; (7.3.4)–(7.3.6).
Follows from: the general-k Fourier-inversion/Gauss-sum/machine in `RNotes.P2M.PartI.lemma_7_3_1_aux`: the primitive character is inverted via its Gauss sum (`ch07_fourier`), the sine series `∑_n sin(2π r n/k)/n^7` is evaluated by Mathlib's `hasSum_one_div_nat_pow_mul_sin` (`hasSum_sin_natdiv`), the Bernoulli polynomial `B₇` is expanded and the even power sums are reduced to odd ones (`sum_chi_bernoulli7_simplified`, `powerSum_six`), and the ordinary series is
regrouped into complete periods (`hasSum_lTerm_of_hasSum`).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open RNotes.P2M.PartI.Lemma731

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.P2M.PartI.Lemma731
theorem solution (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k)
    (hχ : ch07Primitive k χ) (hodd : χ (k - 1) = -1) :
    HasSum (fun m : ℕ => (ch07LTerm k χ 7 m : ℂ))
      (4 * (Real.pi : ℂ) ^ 7 * Complex.I / (315 * (k : ℂ) ^ 8) * ch07Gauss k χ *
      ((31 / 3 : ℂ) * (k : ℂ) ^ 6 * (ch07Moment k χ 1 : ℂ) - (49 / 3 : ℂ) * (k : ℂ) ^ 4 * (ch07Moment k χ 3 : ℂ) +
        7 * (k : ℂ) ^ 2 * (ch07Moment k χ 5 : ℂ) - (ch07Moment k χ 7 : ℂ))) := by
  haveI : NeZero k := ⟨by omega⟩
  have hseries := chi_series_hasSum hk hχ hodd 3 (by norm_num)
  norm_num at hseries
  rw [chi_series_value_seven hk hχ hodd] at hseries
  exact hasSum_lTerm_of_hasSum hk hχ.1 7 hseries

