-- Prove2me | Theorems.hex_12.hex_aa.Thm_PvsNP_McspExploration_bare_mcsp_small_exponent_dyadic_clock_lower
-- name    : PvsNP.McspExploration.bare_mcsp_small_exponent_dyadic_clock_lower
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-06T02:40:54.005001+00:00
-- url     : https://prove2.me/theorems/12aaf33c-4530-5d46-8f70-60152debb8e2
-- title:
--   One-work-tape time lower bound for exact MCSP at arbitrarily small gate exponents
-- statement:
--   For every positive cutoff, does there exist an integer divisor at least that large such that the following worst-case time lower bound holds? The input is a raw truth table on n Boolean variables, in lexicographic order, with length N equal to 2 to the power n. The question is whether its function is computed by at most 2 to the power floor(n/divisor) gates in the native fan-in-two Boolean gate model. Variable zero is the most significant bit of the truth-table index.
--
--   For every deterministic native machine with one initially blank work tape and a one-way read-only input tape, and every constant C, there must be a truth table on which the machine fails to halt with the correct single Boolean output within a number of ticks t satisfying t^100 ≤ C N^101. The same machine and clock constant must work across all table lengths. The statement tests only powers of two.
-- source:
--   Native-gate formulation of the small-threshold one-tape MCSP question motivated by Cheraghchi, Hirahara, Myrisiotis and Yoshida, One-Tape Turing Machine and Branching Program Lower Bounds for MCSP, STACS 2021, Theorem 1 and Appendix A, https://doi.org/10.4230/LIPIcs.STACS.2021.23 . The fixed-divisor clock and native gate semantics come from the workspace derivation of every_small_bare_clock_if_equal.

import Mathlib
import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics Turing.MultiTapeTM.Universal

theorem PvsNP.McspExploration.bare_mcsp_small_exponent_dyadic_clock_lower :
    ∀ cutoff : ℕ, ∃ divisor ≥ max 1 cutoff,
      ∀ (desc : Desc) (constant : ℕ), desc.tapes = 1 →
        (∀ row ∈ desc.table, row.2.inputTape ≠ .neg) →
        ∃ (n : ℕ) (word : List Bool), word.length = 2^n ∧
          ¬ ∃ (answer : Bool) (ticks : ℕ),
            ticks^100 ≤ constant * word.length^101 ∧
            simulate desc (word.map Bool.toNat) ticks = ([answer.toNat], true) ∧
            (answer = true ↔ ∃ f : Table n, gateBound f (2^(n / divisor)) ∧
              List.ofFn (fun i : Fin (2^n) =>
                f (fun j : Fin n => i.val.testBit (n - 1 - j.val))) = word) := by sorry
