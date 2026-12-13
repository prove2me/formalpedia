-- Prove2me | solution 1 for Q789.SealErr.code_wrote_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:22.429023+00:00
-- url     : https://prove2.me/submissions/210ac077-ad47-4ecb-adee-3f62cfa6f93b

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000
import Theorems.hex_8e.hex_fb.Thm_Q789_SealErr_toNat_add_of_q806x

section
-- module Solutions.Q806X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem code_wrote_q806x_oai {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Code m' := by
  intro i hi
  obtain ⟨h1, h2⟩ := hc i hi
  refine ⟨(w.perm _).trans h1, (w.rd _ fun ha => hA _ ha ?_).trans h2⟩
  unfold InImage InRange
  rw [toNat_add_of_q806x _ i (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## Readable loads -/

/-! ## Instructions -/

/-! ## Frame slots -/

end Q789.SealErr
end

theorem solution : type_of% @Q789.SealErr.code_wrote_q806x_oai := @Q789.SealErr.code_wrote_q806x_oai
