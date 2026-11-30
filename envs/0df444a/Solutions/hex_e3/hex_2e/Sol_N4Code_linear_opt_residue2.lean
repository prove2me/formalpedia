-- Prove2me | solution 1 for N4Code.linear_opt_residue2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:52:28.178801+00:00
-- url     : https://prove2.me/submissions/225fc410-f553-4e62-a6d0-98fef7bde1af

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_bc.hex_fc.Thm_N4Code_universalStrictBetter_of_eq_right
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
import Theorems.hex_36.hex_03.Thm_N4Code_universalStrictBetter_of_better_right
import Theorems.hex_fd.hex_19.Thm_N4Code_linear_opt_r2_triple
import Theorems.hex_2c.hex_98.Thm_N4Code_isLinear_linearCode
import Theorems.hex_3f.hex_73.Thm_N4Code_all_odd_counts_of_equivalent
import Theorems.hex_d7.hex_3f.Thm_N4Code_not_all_odd_ideal_r2
import Theorems.hex_04.hex_c6.Thm_N4Code_linear_zero_to_nozero
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k : ℕ} (hk : k ≥ 1) :
    ∀ D : Code (k + k + (k - 1)), IsLinear D →
      ¬ Equivalent (linearCode k k (k - 1)) D →
        UniversalStrictBetter (linearCode k k (k - 1)) D := by
  intro D hlin hne
  let I : Code (k + k + (k - 1)) := linCode k k (k - 1) (by omega)
  by_cases hz : count D 0 = 0
  · -- no zero columns: normalize to the canonical counts
    have hEq : Equivalent D
        (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
      simpa [linCode] using (linear_equiv_linearCode D hlin hz)
    have hneC : ¬ Equivalent I
        (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
      intro hc
      have hc' : Equivalent (linearCode k k (k - 1))
          (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) := by
        simpa [I, linCode] using hc
      exact hne (equivalent_trans hc' (equivalent_symm hEq))
    have hDom := linear_opt_r2_triple hk rfl (count D 3) (count D 5) (count D 6)
      (linear_count_sum_eq D hlin hz) hneC
    have hDom' : UniversalStrictBetter I D :=
      universalStrictBetter_of_eq_left hDom
        (universalEqual_of_equivalent
          D (linCode (count D 3) (count D 5) (count D 6) (linear_count_sum_eq D hlin hz)) hEq)
    simpa [I, linCode] using hDom'
  · -- zero columns: reduce to a zero-column-free code first
    have hz1 : count D 0 ≥ 1 := by omega
    rcases linear_zero_to_nozero D hlin hz1 with ⟨D', hlin', hz0, hbetter, hflag⟩
    have hEq' : Equivalent D'
        (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
      simpa [linCode] using (linear_equiv_linearCode D' hlin' hz0)
    have hIgtD : UniversalStrictBetter I D := by
      by_cases hEqI : Equivalent I D'
      · -- I ~ D': the strict chain or the all-odd contradiction gives I > D
        rcases hflag with hstrict | hallodd
        · have hID' : UniversalEqual I D' :=
            universalEqual_of_equivalent D' I (equivalent_symm hEqI)
          exact universalStrictBetter_of_eq_right hID' hstrict
        · exfalso
          -- D' has all-odd counts; I = (k,k,k−1) does not
          have hlinI : IsLinear I := by
            simpa [I, linCode] using (isLinear_linearCode (a := k) (b := k) (c := k - 1) hk (by omega))
          have hoddI : Odd (count I 3) ∧ Odd (count I 5) ∧ Odd (count I 6) :=
            all_odd_counts_of_equivalent (C := D') (C' := I) hlin' hlinI (equivalent_symm hEqI) hallodd
          have hnot : ¬ (Odd (count I 3) ∧ Odd (count I 5) ∧ Odd (count I 6)) := by
            have hcnt : count I 3 = k ∧ count I 5 = k ∧ count I 6 = k - 1 := by
              have h3 : count I 3 = k := by
                simpa [I, linCode] using (linear_count_3 (n3 := k) (n5 := k) (n6 := k - 1))
              have h5 : count I 5 = k := by
                simpa [I, linCode] using (linear_count_5 (n3 := k) (n5 := k) (n6 := k - 1))
              have h6 : count I 6 = k - 1 := by
                simpa [I, linCode] using (linear_count_6 (n3 := k) (n5 := k) (n6 := k - 1))
              exact ⟨h3, h5, h6⟩
            rcases hcnt with ⟨h3, h5, h6⟩
            rintro ⟨o3, o5, o6⟩
            have hk3 : Odd k := by simpa [h3] using o3
            have hk5 : Odd k := by simpa [h5] using o5
            have hk6 : Odd (k - 1) := by simpa [h6] using o6
            exact not_all_odd_ideal_r2 hk ⟨hk3, hk5, hk6⟩
          exact hnot hoddI
      · -- I > D' via the main descent, then I > D via the reduction chain
        have hneC' : ¬ Equivalent I
            (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
          intro hc
          exact hEqI (equivalent_trans hc (equivalent_symm hEq'))
        have hDom' := linear_opt_r2_triple hk rfl (count D' 3) (count D' 5) (count D' 6)
          (linear_count_sum_eq D' hlin' hz0) hneC'
        have hIgtD' : UniversalStrictBetter I D' :=
          universalStrictBetter_of_eq_left hDom'
            (universalEqual_of_equivalent
              D' (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) hEq')
        exact universalStrictBetter_of_better_right hIgtD' hbetter
    simpa [I, linCode] using hIgtD
end N4Code
