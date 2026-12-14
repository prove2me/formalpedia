-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_3_1_i
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:52:44.846721+00:00
-- url     : https://prove2.me/submissions/12019553-c7e1-4bdf-95a9-16951bdce75c

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Theorems.hex_0a.hex_9c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_3_1_i`

Title: Representation i of the g ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology
theorem solution (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF (ch6MainNum 0 b l q) (fun _ => 1)) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 (ch6MainNum 0 b l q) (fun _ => 1) (ch6G 0 b (l * q) q / ch6G 0 b l q) := by
  have hsum0 : Summable (ch6Term 0 b l q) :=
    (lemma_6_2_2_i 0 b l q hq hb).1
  have hsum1 : Summable (ch6Term 0 b (l * q) q) :=
    (lemma_6_2_2_i 0 b (l * q) q hq hb).1
  refine ⟨hsum0, hsum1, ?_⟩
  have hrec : ∀ n, ch6Tail 0 b l q n = ch6Tail 0 b l q (n+1) +
      ch6MainNum 0 b l q (n+1) * ch6Tail 0 b l q (n+2) :=
    ch6Tail_rec 0 b l q hq hb
  have hsumu : Summable (fun n => ‖ch6MainNum 0 b l q (n+1)‖) :=
    ch6MainNum_summable b l q hq
  have hTlim : Tendsto (ch6Tail 0 b l q) atTop (𝓝 1) :=
    ch6Tail_lim b l q hq hb
  obtain ⟨ha, hd⟩ :=
    ch6_continuant_tendsto_one (ch6MainNum 0 b l q) (ch6Tail 0 b l q) hTlim hrec hsumu
  have hT0 : ch6Tail 0 b l q 0 = qPochInf (-b*q) q * ch6G 0 b l q := by
    unfold ch6Tail ch6P
    simp
  have hT1 : ch6Tail 0 b l q 1 = qPochInf (-b*q) q * ch6G 0 b (l*q) q := by
    unfold ch6Tail ch6P
    simp
  have hW : qPochInf (-b*q) q ≠ 0 := by
    unfold qPochInf
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    intro k
    apply finiteQPoch_ne_zero_of_factors
    intro j
    rw [qPochhammerFactor]
    have hpow : (1:ℂ) - (-b*q)*q^j = 1 + b*q^(j+1) := by ring
    rw [hpow]
    exact hb j
  have hT0ne : ch6Tail 0 b l q 0 ≠ 0 := by
    rw [hT0]
    exact mul_ne_zero hW hG
  have hratio : ch6Tail 0 b l q 1 / ch6Tail 0 b l q 0 =
      ch6G 0 b (l*q) q / ch6G 0 b l q := by
    rw [hT0, hT1]
    rw [mul_div_mul_left _ _ hW]
  have hlim := hd.div ha hT0ne
  rw [hratio] at hlim
  unfold ch6HasCF
  simp only [if_true, one_mul]
  constructor
  · exact ha.eventually_ne hT0ne
  · exact hlim

