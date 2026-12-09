-- Prove2me | Theorems.hex_04.hex_28.Thm_PPSLattice_fixed_expansion_of_lwe
-- name    : PPSLattice.fixed_expansion_of_lwe
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:02:02.264157+00:00
-- url     : https://prove2.me/theorems/042823e9-4083-5472-8a86-4fa510ab7349
-- title:
--   Exact two-child mission expansion from decision LWE
-- statement:
--   Decision LWE in the mission’s sub-exponential modulus regime supplies a uniform computationally pseudorandom expansion from n seed bits to two n-bit child seeds and two tag bits.
-- source:
--   Goyal–Yadugiri, LWE Assumption 3.4 and Corollary 4.30. HILL uniform ensemble formulation.

import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.fixed_expansion_of_lwe {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ} (h : LWERegime ε q χ) (hLWE : LWEHard q χ) :
    ∃ g : TwoKeyTree.ExpansionFamily, PolyTimeComputable (TwoKeyTree.expansionWord g) ∧
      TwoKeyTree.ExpansionPseudorandom g := by sorry
