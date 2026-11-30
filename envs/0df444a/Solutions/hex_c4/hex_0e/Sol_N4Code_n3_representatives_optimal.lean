-- Prove2me | solution 1 for N4Code.n3_representatives_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:06:33.839729+00:00
-- url     : https://prove2.me/submissions/1a7f296e-4951-486a-9ef8-659f5fd18dca

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_d1.hex_65.Thm_N4Code_n3_strict_better_of_not_InOptimal3
import Theorems.hex_ae.hex_55.Thm_N4Code_n3_inSet_universalEqual_linear120
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_2c.hex_d9.Thm_N4Code_exists_optimal_code
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (R : Code 3) (hR : InOptimal3 R) :
    ∀ D : Code 3, UniversalBetter R D := by
  intro D ε hε0 hε1
  rcases exists_optimal_code 3 ε with ⟨O, hO⟩
  have hOclass : InSet3 O := by
    by_contra hnot
    have hnotAll : ∀ C' : Code 3, Equivalent O C' → ¬ InOptimal3 C' := by
      intro C' hEq hIn
      exact hnot ⟨C', hEq, hIn⟩
    rcases n3_strict_better_of_not_InOptimal3 O hnotAll with ⟨E, hE⟩
    have hgt : lambda E ε > lambda O ε := hE ε hε0 hε1
    have hge : lambda O ε ≥ lambda E ε := hO E
    linarith
  have hOeq : UniversalEqual O (linearCode 1 2 0) := n3_inSet_universalEqual_linear120 hOclass
  have hReq : UniversalEqual R (linearCode 1 2 0) := by
    exact n3_inSet_universalEqual_linear120 ⟨R, equivalent_refl R, hR⟩
  have hRO : UniversalEqual R O := universalEqual_trans hReq (universalEqual_symm hOeq)
  have hlambda : lambda R ε = lambda O ε := hRO ε hε0 hε1
  rw [hlambda]
  exact hO D
end N4Code
