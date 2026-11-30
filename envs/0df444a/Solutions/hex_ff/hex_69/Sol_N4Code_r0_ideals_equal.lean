-- Prove2me | solution 1 for N4Code.r0_ideals_equal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:19.260969+00:00
-- url     : https://prove2.me/submissions/3067bf9f-40a4-46ab-a751-caf7162d6784

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f7.hex_25.Thm_N4Code_universalEqual_of_equiv_left
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans
import Theorems.hex_c1.hex_24.Thm_N4Code_even_add_two_iff
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_55.hex_be.Thm_N4Code_linCode_swap23_equiv
import Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
import Theorems.hex_b9.hex_ea.Thm_N4Code_linCode_m1_equal_transport
import Theorems.hex_9b.hex_c6.Thm_N4Code_universalEqual_of_eq
import Theorems.hex_92.hex_83.Thm_N4Code_universalEqual_refl
import Theorems.hex_e5.hex_af.Thm_N4Code_linCode_eq_of_counts
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1))
    (hsumI1 : (k + 1) + (k + 1) + (k - 2) = n)
    (hsumI2 : (k + 1) + k + (k - 1) = n) :
    UniversalEqual (linCode (k + 1) (k + 1) (k - 2) hsumI1)
      (linCode (k + 1) k (k - 1) hsumI2) := by
  have hsumA : k + (k + 1) + (k - 1) = n := by omega
  have hpar : SameParity (k + 1) (k - 2 + 1) (k + 1) := by
    have h1 : Even (k + 1) ↔ Even (k - 2 + 1) := by
      have : k + 1 = (k - 2 + 1) + 2 := by omega
      rw [this]
      exact even_add_two_iff (k - 2 + 1)
    simp [SameParity, h1]
  have hcmp := (linear_compare (k + 1) (k - 2) (k + 1) (by omega : 0 < k + 1)).1 hpar
  have hT : UniversalEqual (linCode k (k + 1) (k - 1) hsumA)
      (linCode (k + 1) (k + 1) (k - 2) hsumI1) := by
    have hT0 := linCode_m1_equal_transport (a := k + 1) (b := k + 1) (c := k - 2)
      (by omega : 1 ≤ k + 1) hsumI1 (by omega : (k + 1 - 1) + (k + 1) + (k - 2 + 1) = n) hcmp
    have hCast : linCode k (k + 1) (k - 1) hsumA =
        linCode (k + 1 - 1) (k + 1) (k - 2 + 1) (by omega : (k + 1 - 1) + (k + 1) + (k - 2 + 1) = n) := by
      apply linCode_eq_of_counts
      · omega
      · omega
      · omega
    exact universalEqual_trans (universalEqual_of_eq hCast) hT0
  have hsumC : (k - 1) + (k + 1) + k = n := by omega
  have hsumD : (k - 1) + k + (k + 1) = n := by omega
  have e0 : Equivalent (linCode k (k + 1) (k - 1) hsumA) (linCode (k - 1) (k + 1) k hsumC) :=
    linCode_swap13_equiv hsumA hsumC
  have e1 : Equivalent (linCode (k - 1) (k + 1) k hsumC) (linCode (k - 1) k (k + 1) hsumD) :=
    linCode_swap23_equiv hsumC hsumD
  have e2 : Equivalent (linCode (k - 1) k (k + 1) hsumD) (linCode (k + 1) k (k - 1) hsumI2) :=
    linCode_swap13_equiv hsumD hsumI2
  have hEq : Equivalent (linCode k (k + 1) (k - 1) hsumA) (linCode (k + 1) k (k - 1) hsumI2) :=
    equivalent_trans (equivalent_trans e0 e1) e2
  have hUB : UniversalEqual (linCode (k + 1) k (k - 1) hsumI2) (linCode k (k + 1) (k - 1) hsumA) :=
    universalEqual_of_equiv_left hEq (universalEqual_refl (linCode k (k + 1) (k - 1) hsumA))
  exact universalEqual_trans (universalEqual_symm hT) (universalEqual_symm hUB)
end N4Code
