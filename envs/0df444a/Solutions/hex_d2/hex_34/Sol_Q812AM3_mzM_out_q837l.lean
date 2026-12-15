-- Prove2me | solution 1 for Q812AM3.mzM_out_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:05.494653+00:00
-- url     : https://prove2.me/submissions/2ad1e7da-6c73-467c-8059-9258ac3e71d9

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_9c.hex_03.Thm_Q812AM3_mz_cells_out_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Y
/-!
# q812 `__malloc_alloc_meta` (Brief R): a successful `mprotect(P, 4096, PROT_READ|PROT_WRITE)`

`mprotect_ok`: on a page-aligned, all-`protNone` page below `2^48` with `4096` bytes of budget,
`execMprotect` sets the page read-write, charges `4096`, and returns `0`.
Projections of `setPermNonFrozen` (`spnf_perm`, `spnf_vm`, `spnf_rd`), `wrote_spnf`, and the
wrapped memory (`wrap_mp`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem spnf_cells_neg {m : Memory} {P : BitVec 64} {n : Nat} {q : Perm} {a : BitVec 64}
    (h : ¬ (decide ((a - P).toNat < n) && (m.perm a).mapped && !(m.perm a).frozen) = true) :
    (m.setPermNonFrozen P n q).cells a = m.cells a := by
  unfold Mem.setPermNonFrozen; dsimp only; rw [if_neg h]

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZN
/-!
# q812 `__malloc_alloc_meta` (Brief R): musl's `mmap` with `MAP_FIXED`

`mmapFxRun`: musl's `mmap` (`0x100d114`) with `flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`,
`prot = PROT_NONE` and `len = 4096` at a page-aligned `A` without frozen bytes: the fixed branch
(`tbnz w19, #4` taken) saves `x1`, `x5`, calls `__vm_wait` (with `vmlock` zero), reloads them and
joins the common path; the kernel's deterministic `MAP_FIXED` result is `A`. The memory after the
call is `mzM (unmapNonFrozen A 4096) A 4096` with the 96 bytes below the entry stack pointer
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd)
open Q812L2
open Q812CI (mmRegsI )

theorem mzM_out_q837l_oai {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ (a - x).toNat < n) :
    (mzM m x n).cells a = m.cells a := by
  unfold mzM
  rw [spnf_cells_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h' => h h'.1.1),
    mz_cells_out_q837l h]

attribute [local irreducible] sxtwV zx

end Q812AM3
end

theorem solution : type_of% @Q812AM3.mzM_out_q837l_oai := @Q812AM3.mzM_out_q837l_oai
