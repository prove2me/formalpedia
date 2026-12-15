-- Prove2me | Theorems.hex_11.hex_88.Thm_CatalyticLib_exec_reg_bound
-- name    : CatalyticLib.exec_reg_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:16:04.606818+00:00
-- url     : https://prove2.me/theorems/11887789-c11d-514e-b8cf-300a2c0e44a9
-- title:
--   Programs keep registers below the width
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output. Operations are increment, decrement, clear, move, add, subtract, shift left, shift right, head moves, a catalytic write and an emit; programs are built from operations by sequencing, conditionals and loops.
--
--   If a program takes a state whose registers are all below $2^W$ to another state at width $W$, then the registers of the final state are all below $2^W$.
--
--   Every operation of the language is reduced modulo $2^W$ or cannot increase a register, so this is an induction on the execution.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- Every program keeps all registers below `2 ^ w`. -/
theorem exec_reg_bound {R : ℕ} {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    (∀ r, s.reg r < 2 ^ w) → ∀ r, s'.reg r < 2 ^ w := by sorry

end CatalyticLib
