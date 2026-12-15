-- Prove2me | Theorems.hex_39.hex_f7.Thm_CatalyticLib_divProg_spec
-- name    : CatalyticLib.divProg_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:15:01.239343+00:00
-- url     : https://prove2.me/theorems/39f7b16d-72a7-5729-9d0b-bca87586791e
-- title:
--   Specification of the division macro
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output. Operations are increment, decrement, clear, move, add, subtract, shift left, shift right, head moves, a catalytic write and an emit; programs are built from operations by sequencing, conditionals and loops.
--
--   Let `num`, `b`, `q` be three distinct registers and let $s$ be a state in which `b` holds a positive value and `num` holds a value below $2^W$. Then `divProg num b q` halts from $s$ within $3\,\mathrm{num}+4$ steps in a state in which `q` holds $\lfloor \mathrm{num}/b\rfloor$, every register other than `q` and `num` is unchanged, and the input head, the catalytic tape and the output are unchanged.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- `divProg num b q` stores `num / b` in `q`, clobbers only `num`, leaves the heads, tape and output alone, and runs in `3 * num + 4` steps. -/
theorem divProg_spec {R : ℕ} {x : List Bool} {w : ℕ} (num b q : Fin R) (h1 : num ≠ q) (h2 : b ≠ q) (h3 : b ≠ num) (s : St R)
    (hb : 0 < s.reg b) (hv : s.reg num < 2 ^ w) :
    ∃ s' t, Exec x w (divProg num b q) s s' t ∧ s'.reg q = s.reg num / s.reg b ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * s.reg num + 4 := by sorry

end CatalyticLib
