-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_4_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:22:37.285678+00:00
-- url     : https://prove2.me/submissions/7c86415a-798f-4ec8-a168-40e2d65fef6f

import Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
import Definitions.hex_8a.hex_76.Def_RamanujanLostNotebook_PartI_ch05_ch05TRatio
import Definitions.hex_5a.hex_03.Def_RNotes_PartI_Chapter05_Entry_5_4_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_4_2_a`

Title: Two singular moduli give a finite-fraction zero.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.4.2, p. 138, eq. (5.4.10).
Follows from: `RNotes.PartI.Chapter05.Entry_5_4_2.entry_5_4_2_cf` (equation (5.4.10)), with `RNotes.PartI.Chapter05.Entry_5_4_2.t_eqn` (t^4 - t^3 - t^2 - t + 1 = 0) and `RNotes.PartI.Chapter05.Entry_5_4_2.t_pos` (0 < t < 1); no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: hypotheses on k (K'/K = √39) and l (L'/L = √(13/3)) given explicitly vs rnote `RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 39 k` and `IsSingularModulus (13 / 3) l` (same facts; ch05K = completeEllipticK in form).
Difference: ch05TRatio k l (Real.rpow) vs rnote `Entry_5_4_2.t k l` = (k · compl k / (l · compl l))^(1/12); same formula up to unfolding.
Difference: extra conjuncts 1 - t^3 ≠ 0 and 1 - t^2/(1 - t^3) ≠ 0; not in rnote, follow from t_pos and t_eqn (unchecked).
Difference: rnote's innermost term is t^3/1, the node's is t^3 (div_one).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (hK : ch05K (Real.sqrt (1 - k ^ 2)) / ch05K k = Real.sqrt 39)
    (hL : ch05K (Real.sqrt (1 - l ^ 2)) / ch05K l = Real.sqrt (13 / 3 : ℝ)) :
    let t := ch05TRatio k l
    1 - t ^ 3 ≠ 0 ∧ 1 - t ^ 2 / (1 - t ^ 3) ≠ 0 ∧
      1 - t / (1 - t ^ 2 / (1 - t ^ 3)) = 0 := by
  have hk : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 39 k :=
    ⟨hk0, hk1, hK⟩
  have hl : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus (13 / 3) l :=
    ⟨hl0, hl1, hL⟩
  let u : ℝ := RNotes.PartI.Chapter05.Entry_5_4_2.t k l
  change 1 - u ^ 3 ≠ 0 ∧ 1 - u ^ 2 / (1 - u ^ 3) ≠ 0 ∧
    1 - u / (1 - u ^ 2 / (1 - u ^ 3)) = 0
  have hp : 0 < u ∧ u < 1 :=
    RNotes.PartI.Chapter05.Entry_5_4_2.t_pos k l hk hl
  have he : u ^ 4 - u ^ 3 - u ^ 2 - u + 1 = 0 :=
    RNotes.PartI.Chapter05.Entry_5_4_2.t_eqn k l hk hl
  have h3 : 0 < 1 - u ^ 3 :=
    sub_pos.mpr (pow_lt_one₀ hp.1.le hp.2 (by decide))
  have h2 : 1 - u ^ 2 / (1 - u ^ 3) = u := by
    field_simp [h3.ne']
    linear_combination he
  refine ⟨h3.ne', ?_, ?_⟩
  · rw [h2]
    exact hp.1.ne'
  · rw [h2, div_self hp.1.ne', sub_self]
