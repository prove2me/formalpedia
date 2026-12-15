-- Prove2me | Theorems.hex_3d.hex_2e.Thm_CatalyticLib_mulProg_spec
-- name    : CatalyticLib.mulProg_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:15:26.667385+00:00
-- url     : https://prove2.me/theorems/3d2e6241-84e4-5074-8a9a-8b19d772f025
-- title:
--   Specification of the multiplication macro
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output. Operations are increment, decrement, clear, move, add, subtract, shift left, shift right, head moves, a catalytic write and an emit; programs are built from operations by sequencing, conditionals and loops.
--
--   Let `a`, `b`, `dst`, `cnt` be registers with `dst` different from `cnt` and `b` different from both, and let $s$ be a state in which $a\cdot b<2^W$. Then `mulProg a b dst cnt` halts from $s$ within $3a+5$ steps in a state in which `dst` holds $a\cdot b$, every register other than `dst` and `cnt` is unchanged, and the input head, the catalytic tape and the output are unchanged.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- `mulProg a b dst cnt` stores `a * b` in `dst`, clobbers only `cnt`, leaves the heads, tape and output alone, and runs in `3 * a + 5` steps. -/
theorem mulProg_spec {R : ℕ} {x : List Bool} {w : ℕ} (a b dst cnt : Fin R) (h1 : dst ≠ cnt) (h2 : b ≠ dst) (h3 : b ≠ cnt)
    (s : St R) (hv : s.reg a * s.reg b < 2 ^ w) :
    ∃ s' t, Exec x w (mulProg a b dst cnt) s s' t ∧ s'.reg dst = s.reg a * s.reg b ∧
      (∀ q, q ≠ dst → q ≠ cnt → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * s.reg a + 5 := by sorry

end CatalyticLib
