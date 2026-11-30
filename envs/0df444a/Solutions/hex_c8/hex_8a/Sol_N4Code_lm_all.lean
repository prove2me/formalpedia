-- Prove2me | solution 1 for N4Code.lm_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:19.683269+00:00
-- url     : https://prove2.me/submissions/773cbdc2-11ed-4d49-9d02-98a3e206562d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_21.hex_b4.Thm_N4Code_flipHighColumns_equiv
import Theorems.hex_29.hex_69.Thm_N4Code_flipHighColumns_mem17
import Theorems.hex_82.hex_45.Thm_N4Code_degenerate_to_linear_strict
import Theorems.hex_fe.hex_18.Thm_N4Code_noStrict_of_equiv
import Theorems.hex_44.hex_5b.Thm_N4Code_lm_types_1356
import Theorems.hex_e0.hex_90.Thm_N4Code_lm_caseB_col2_reduce
import Theorems.hex_49.hex_7d.Thm_N4Code_lm_caseB_col4_reduce
import Theorems.hex_74.hex_a0.Thm_N4Code_lm_caseB_col7_reduce
import Theorems.hex_25.hex_01.Thm_N4Code_lm_caseC_2_reduce
import Theorems.hex_73.hex_42.Thm_N4Code_lm_caseC_4_reduce
import Theorems.hex_b0.hex_e8.Thm_N4Code_lm_caseC_no7_reduce
import Theorems.hex_b8.hex_13.Thm_N4Code_lm_caseC_14_reduce
import Theorems.hex_1b.hex_b1.Thm_N4Code_lm_caseC_24_reduce
import Theorems.hex_50.hex_af.Thm_N4Code_lm_case1
import Theorems.hex_bc.hex_44.Thm_N4Code_totalCounts_1356_of_mem
import Theorems.hex_30.hex_fd.Thm_N4Code_lm_caseC_17
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 14)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧
      (IsLinear C' ∨ ClassI C' ∨ ClassII C' ∨ ClassIII C') := by
  let C₁ : Code n := flipHighColumns C
  have hEq1 : Equivalent C C₁ := flipHighColumns_equiv C
  have hnoStrict1 : ∀ D : Code n, UniversalStrictBetter D C₁ → False :=
    noStrict_of_equiv hnoStrict hEq1
  have hcols1 : ∀ t : Fin n, 1 ≤ colVal (C₁ t) ∧ colVal (C₁ t) ≤ 7 := by
    intro t
    have hm := flipHighColumns_mem17 C hcols t
    have hm' : colVal (C₁ t) = 1 ∨ colVal (C₁ t) = 2 ∨ colVal (C₁ t) = 3 ∨ colVal (C₁ t) = 4 ∨
        colVal (C₁ t) = 5 ∨ colVal (C₁ t) = 6 ∨ colVal (C₁ t) = 7 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hm' with hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 <;> constructor <;> omega
  by_cases hA : count C₁ 1 = 0 ∧ count C₁ 2 = 0 ∧ count C₁ 4 = 0 ∧ count C₁ 7 = 0
  · -- Case 0: |1|=|2|=|4|=|7|=0 → columns in {3,5,6} → linear or strict
    -- contradiction
    have htot1356 : totalCounts C₁ {1,3,5,6} = n :=
      totalCounts_1356_of_mem C₁ (fun t => lm_types_1356 C₁ hcols1 hA.2.1 hA.2.2.1 hA.2.2.2 t)
    by_cases hlin : IsLinear C₁
    · exact ⟨C₁, hEq1, Or.inl hlin⟩
    · rcases degenerate_to_linear_strict C₁ hn htot1356 hA.1 hlin with ⟨D, _hlinD, hstrict⟩
      exfalso
      exact hnoStrict1 D hstrict
  · by_cases hC : (0 < count C₁ 1 ∧ 0 < count C₁ 7) ∨ (0 < count C₁ 2 ∧ 0 < count C₁ 7) ∨
      (0 < count C₁ 4 ∧ 0 < count C₁ 7) ∨ (count C₁ 7 = 0 ∧ 0 < count C₁ 1 ∧ 0 < count C₁ 2) ∨
      (count C₁ 7 = 0 ∧ 0 < count C₁ 1 ∧ 0 < count C₁ 4) ∨
      (count C₁ 7 = 0 ∧ 0 < count C₁ 2 ∧ 0 < count C₁ 4)
    · -- Case 2: at least two of |1|,|2|,|4|,|7| positive
      rcases hC with h17 | h27 | h47 | h12 | h14 | h24
      · rcases lm_caseC_17 C₁ hcols1 h17.1 h17.2 hnoStrict1 with ⟨C', hEq, hcl⟩
        exact ⟨C', equivalent_trans hEq1 hEq, Or.inr hcl⟩
      · rcases lm_caseC_2_reduce C₁ hcols1 h27.1 h27.2 with ⟨Ct, hEqCt, h1', h7', hcolsCt⟩
        rcases lm_caseC_17 Ct hcolsCt h1' h7' (noStrict_of_equiv hnoStrict1 hEqCt) with ⟨C', hEqC', hcl⟩
        exact ⟨C', equivalent_trans hEq1 (equivalent_trans hEqCt hEqC'), Or.inr hcl⟩
      · rcases lm_caseC_4_reduce C₁ hcols1 h47.1 h47.2 with ⟨Ct, hEqCt, h1', h7', hcolsCt⟩
        rcases lm_caseC_17 Ct hcolsCt h1' h7' (noStrict_of_equiv hnoStrict1 hEqCt) with ⟨C', hEqC', hcl⟩
        exact ⟨C', equivalent_trans hEq1 (equivalent_trans hEqCt hEqC'), Or.inr hcl⟩
      · rcases lm_caseC_no7_reduce C₁ hcols1 h12.1 h12.2.1 h12.2.2 with ⟨Ct, hEqCt, h1', h7', hcolsCt⟩
        rcases lm_caseC_17 Ct hcolsCt h1' h7' (noStrict_of_equiv hnoStrict1 hEqCt) with ⟨C', hEqC', hcl⟩
        exact ⟨C', equivalent_trans hEq1 (equivalent_trans hEqCt hEqC'), Or.inr hcl⟩
      · rcases lm_caseC_14_reduce C₁ hcols1 h14.1 h14.2.1 h14.2.2 with ⟨Ct, hEqCt, h1', h2', h7zCt, hcolsCt⟩
        rcases lm_caseC_no7_reduce Ct hcolsCt h7zCt h1' h2' with ⟨Ct2, hEqCt2, h1'', h7'', hcolsCt2⟩
        rcases lm_caseC_17 Ct2 hcolsCt2 h1'' h7''
          (noStrict_of_equiv hnoStrict1 (equivalent_trans hEqCt hEqCt2)) with ⟨C', hEqC', hcl⟩
        exact ⟨C', equivalent_trans hEq1 (equivalent_trans (equivalent_trans hEqCt hEqCt2) hEqC'), Or.inr hcl⟩
      · rcases lm_caseC_24_reduce C₁ hcols1 h24.1 h24.2.1 h24.2.2 with ⟨Ct, hEqCt, h1', h2', h7zCt, hcolsCt⟩
        rcases lm_caseC_no7_reduce Ct hcolsCt h7zCt h1' h2' with ⟨Ct2, hEqCt2, h1'', h7'', hcolsCt2⟩
        rcases lm_caseC_17 Ct2 hcolsCt2 h1'' h7''
          (noStrict_of_equiv hnoStrict1 (equivalent_trans hEqCt hEqCt2)) with ⟨C', hEqC', hcl⟩
        exact ⟨C', equivalent_trans hEq1 (equivalent_trans (equivalent_trans hEqCt hEqCt2) hEqC'), Or.inr hcl⟩
    · -- Case 1: exactly one of |1|,|2|,|4|,|7| positive
      by_cases h7 : 0 < count C₁ 7
      · have h1z : count C₁ 1 = 0 := by
          by_contra hn1
          have h1p : 0 < count C₁ 1 := by omega
          exact hC (Or.inl ⟨h1p, h7⟩)
        have h2z : count C₁ 2 = 0 := by
          by_contra hn2
          have h2p : 0 < count C₁ 2 := by omega
          exact hC (Or.inr (Or.inl ⟨h2p, h7⟩))
        have h4z : count C₁ 4 = 0 := by
          by_contra hn4
          have h4p : 0 < count C₁ 4 := by omega
          exact hC (Or.inr (Or.inr (Or.inl ⟨h4p, h7⟩)))
        rcases lm_caseB_col7_reduce C₁ hcols1 h7 h1z h2z h4z with ⟨Ct, hEqCt, h1', hcolsCt⟩
        have htotCt : totalCounts Ct {1,3,5,6} = n := totalCounts_1356_of_mem Ct hcolsCt
        rcases lm_case1 Ct htotCt h1' (noStrict_of_equiv hnoStrict1 hEqCt) with ⟨C', hEqC', hcl⟩
        exact ⟨C', equivalent_trans hEq1 (equivalent_trans hEqCt hEqC'), Or.inr hcl⟩
      · have h7z : count C₁ 7 = 0 := by omega
        by_cases h1 : 0 < count C₁ 1
        · have h2z : count C₁ 2 = 0 := by
            by_contra hn2
            have h2p : 0 < count C₁ 2 := by omega
            exact hC (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7z, h1, h2p⟩))))
          have h4z : count C₁ 4 = 0 := by
            by_contra hn4
            have h4p : 0 < count C₁ 4 := by omega
            exact hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7z, h1, h4p⟩)))))
          have htot : totalCounts C₁ {1,3,5,6} = n :=
            totalCounts_1356_of_mem C₁ (fun t => lm_types_1356 C₁ hcols1 h2z h4z h7z t)
          rcases lm_case1 C₁ htot h1 hnoStrict1 with ⟨C', hEq, hcl⟩
          exact ⟨C', equivalent_trans hEq1 hEq, Or.inr hcl⟩
        · have h1z : count C₁ 1 = 0 := by omega
          by_cases h2 : 0 < count C₁ 2
          · have h4z : count C₁ 4 = 0 := by
              by_contra hn4
              have h4p : 0 < count C₁ 4 := by omega
              exact hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7z, h2, h4p⟩)))))
            rcases lm_caseB_col2_reduce C₁ hcols1 h2 h1z h4z h7z with ⟨Ct, hEqCt, h1', hcolsCt⟩
            have htotCt : totalCounts Ct {1,3,5,6} = n := totalCounts_1356_of_mem Ct hcolsCt
            rcases lm_case1 Ct htotCt h1' (noStrict_of_equiv hnoStrict1 hEqCt) with ⟨C', hEqC', hcl⟩
            exact ⟨C', equivalent_trans hEq1 (equivalent_trans hEqCt hEqC'), Or.inr hcl⟩
          · have h2z : count C₁ 2 = 0 := by omega
            by_cases h4 : 0 < count C₁ 4
            · rcases lm_caseB_col4_reduce C₁ hcols1 h4 h1z h2z h7z with ⟨Ct, hEqCt, h1', hcolsCt⟩
              have htotCt : totalCounts Ct {1,3,5,6} = n := totalCounts_1356_of_mem Ct hcolsCt
              rcases lm_case1 Ct htotCt h1' (noStrict_of_equiv hnoStrict1 hEqCt) with ⟨C', hEqC', hcl⟩
              exact ⟨C', equivalent_trans hEq1 (equivalent_trans hEqCt hEqC'), Or.inr hcl⟩
            · have h4z : count C₁ 4 = 0 := by omega
              exact False.elim (hA ⟨h1z, h2z, h4z, h7z⟩)
end N4Code
