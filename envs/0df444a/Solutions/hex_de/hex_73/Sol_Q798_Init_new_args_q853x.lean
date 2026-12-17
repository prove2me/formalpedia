-- Prove2me | solution 1 for Q798.Init.new_args_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:08:46.918073+00:00
-- url     : https://prove2.me/submissions/56201f15-3a61-4573-9aea-03fc2899641d

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q853X.Q791.CtxApi
/-!
# M16: facts at the entry of an API function on a context object

From `ApiPre`, `ObjOk` and `CtxHolds CInv`: the argument registers, the object's bytes
read-write, the `ctx->aead` pointer (the same in both runs: it is fixed by the public `ae`,
`zeroed`), and the success-path postcondition of a leaf-shaped run (`LeafFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s : State}

/-- The fields of `ApiPre` this file uses. -/
theorem apiPre_parts (hA : ApiPre HInv EInv env p sh s) :
    HInv env p.L p.R p.b p.n p.t s ∧ ArgsAtExcept s sh.args sh.free ∧
      (∀ i : BitVec 5, i.toNat < min 8 sh.args.length → i.toNat ∉ sh.free → ¬ p.sec.regs i) ∧
      ¬ p.sec.regs 30 := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _, _, _, _, hreg, h30, _,
    _⟩ := hA
  exact ⟨hHI, hargs, hreg, h30⟩

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q798.NewPro1
/-!
# q798 `new`: the prologue, up to `bl OPENSSL_malloc`

```
1005174 stp x29, x30, [sp, #-64]!; stp x22, x21, [sp, #32]; mov x22, x0; mov w0, #576
1005184 str x23, [sp, #16]; mov x29, sp; mov x21, x1; stp x20, x19, [sp, #48]
1005194 mov x19, x3; mov x20, x2
100519c bl OPENSSL_malloc
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : State}

theorem new_args_q853x_oai (hA : ApiPre HInv EInv env p (newShape p) s) :
    s.regs.read 0#5 = aeadAddr p.ae ∧ s.regs.read 1#5 = p.key.1 ∧ s.regs.read 2#5 = len64 p.key.2 ∧
      s.regs.read 3#5 = len64 p.k1 ∧ ∀ i : BitVec 5, i.toNat < 4 → ¬ p.sec.regs i := by
  obtain ⟨_, ⟨ha, _⟩, hreg, _⟩ := apiPre_parts hA
  refine ⟨ha 0 (by simp [newShape]) (by omega) (by simp [newShape]),
    ha 1 (by simp [newShape]) (by omega) (by simp [newShape]),
    ha 2 (by simp [newShape]) (by omega) (by simp [newShape]),
    ha 3 (by simp [newShape]) (by omega) (by simp [newShape]),
    fun i hi => hreg i (by simp [newShape]; omega) (by simp [newShape])⟩

end

end Q798.Init
end

theorem solution : type_of% @Q798.Init.new_args_q853x_oai := @Q798.Init.new_args_q853x_oai
