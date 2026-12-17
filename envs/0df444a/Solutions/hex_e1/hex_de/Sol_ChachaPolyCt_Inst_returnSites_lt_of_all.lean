-- Prove2me | solution 1 for ChachaPolyCt.Inst.returnSites_lt_of_all
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:27.617651+00:00
-- url     : https://prove2.me/submissions/363e7013-5c13-44bc-bab1-93cf8ff2f870

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

section
section
/-!
# Instance layer, part A: the loaded image, the shared environment, the static layout

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `ImageLoaded`, code at
`0x1001000`, `EnvOk`/`EnvKept`, the image's fixed static regions and the return-site table.
Lifted from q770 (Env), q772 (Common), q789 (Compose, SealErrBase), q793, q794 (Bridge) and
q812 (Wrap, Calloc4, ReallocC, Frame2, AllocMetaV3_A, Realloc3W).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Helpers -/

/-! ## Layout facts -/

/-! ## Return sites -/

theorem returnSites_lt_of_all_dev (e : BitVec 64) (c : Nat)
    (h : (returnSites e).all (fun r => decide (r.toNat < c)) = true) :
    ∀ r ∈ returnSites e, r.toNat < c := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa using this

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution (e : BitVec 64) (c : Nat)
    (h : (returnSites e).all (fun r => decide (r.toNat < c)) = true) :
    ∀ r ∈ returnSites e, r.toNat < c := by
  apply ChachaPolyCt.Inst.returnSites_lt_of_all_dev <;> assumption

end
