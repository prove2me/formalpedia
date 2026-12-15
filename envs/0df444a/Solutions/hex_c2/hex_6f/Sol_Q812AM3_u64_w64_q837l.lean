-- Prove2me | solution 1 for Q812AM3.u64_w64_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:19.703849+00:00
-- url     : https://prove2.me/submissions/e22ff0b6-61a6-41c0-b4f4-53b5ff233544

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

end Q772
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem u64_w64_q837l_oai {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64_q837l (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  rw [len_leBytes64_q837l] at hi
  refine ⟨W.isRw_q837l (h i hi), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-! ## Ranges -/

/-! ## Carved `meta` slots -/

/-! ## The free ring without its head -/

end Q812AM3
end

theorem solution : type_of% @Q812AM3.u64_w64_q837l_oai := @Q812AM3.u64_w64_q837l_oai
