-- Prove2me | solution 1 for N4Code.class1_one_col6_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:21:05.53962+00:00
-- url     : https://prove2.me/submissions/5a7a1165-8b0d-40bc-a6fc-2e6fa1696214

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps
import Theorems.hex_80.hex_75.Thm_N4Code_class1_one_col3_strict
import Theorems.hex_15.hex_9f.Thm_N4Code_class1_one_col3_strict_eq
import Theorems.hex_de.hex_03.Thm_N4Code_class1_one_col3_strict_zero
import Theorems.hex_91.hex_18.Thm_N4Code_count_swap36Code_one
import Theorems.hex_e1.hex_1f.Thm_N4Code_count_swap36Code_three
import Theorems.hex_b4.hex_85.Thm_N4Code_count_swap36Code_five
import Theorems.hex_f7.hex_1c.Thm_N4Code_count_swap36Code_six
import Theorems.hex_23.hex_44.Thm_N4Code_ClassI_swap36Code
import Theorems.hex_5d.hex_bb.Thm_N4Code_class1_col6_from_dom

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (h : ClassI C)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (h36 : count C 6 ≤ count C 3) (h56 : count C 6 ≤ count C 5)
    (hpos35 : 2 ≤ count C 3 + count C 5) :
    UniversalStrictBetter (replaceColumn C t col6) C := by
  rcases classI_hyps C h with ⟨htypes, _hpar35, _hpar36, _hpar53, _htotal⟩
  let C36 : Code n := swap36Code C
  have h36Class : ClassI C36 := ClassI_swap36Code C h
  rcases classI_hyps C36 h36Class with ⟨htypes36, hpar3536, hpar3636, hpar5336, htotal36⟩
  have h136 : count C36 1 = 1 := by
    rw [count_swap36Code_one C htypes, h1]
  have hcol36 : C36 t = col1 := by
    dsimp [C36]
    simp [swap36Code, hcol, colVal_col1]
  have hc336 : count C36 3 = count C 6 := count_swap36Code_three C htypes
  have hc536 : count C36 5 = count C 5 := count_swap36Code_five C htypes
  have hc636 : count C36 6 = count C 3 := count_swap36Code_six C htypes
  have h3536 : count C36 3 ≤ count C36 5 := by
    rw [hc336, hc536]
    exact h56
  have h3636 : count C36 3 ≤ count C36 6 := by
    rw [hc336, hc636]
    exact h36
  by_cases hz : count C 6 = 0
  · -- |3|' = 0
    have hz36 : count C36 3 = 0 := by rw [hc336, hz]
    have hpos5636 : 2 ≤ count C36 5 + count C36 6 := by
      rw [hc536, hc636]
      omega
    have hdom : UniversalStrictBetter (replaceColumn C36 t col3) C36 :=
      class1_one_col3_strict_zero C36 t htypes36 h136 hcol36 hpar3536 hpar3636 hpar5336 h3536 h3636 htotal36 hz36 hpos5636
    exact class1_col6_from_dom C t htypes hdom
  · -- |3|' > 0
    have hpos36 : 0 < count C36 3 := by rw [hc336]; omega
    by_cases heq : count C36 3 = count C36 6
    · have hdom : UniversalStrictBetter (replaceColumn C36 t col3) C36 :=
        class1_one_col3_strict_eq C36 t htypes36 h136 hcol36 hpar3536 hpar3636 hpar5336 h3536 h3636 htotal36 hpos36 heq
      exact class1_col6_from_dom C t htypes hdom
    · have hlt : count C36 3 < count C36 6 := by omega
      have hdom : UniversalStrictBetter (replaceColumn C36 t col3) C36 :=
        class1_one_col3_strict C36 t htypes36 h136 hcol36 hpar3536 hpar3636 hpar5336 h3536 h3636 htotal36 hpos36 hlt
      exact class1_col6_from_dom C t htypes hdom
end N4Code
