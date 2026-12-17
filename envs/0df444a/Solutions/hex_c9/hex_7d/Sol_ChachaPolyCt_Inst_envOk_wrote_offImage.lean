-- Prove2me | solution 1 for ChachaPolyCt.Inst.envOk_wrote_offImage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:48.924694+00:00
-- url     : https://prove2.me/submissions/90c3cda9-ba3e-4e33-8c79-b89b865f9350

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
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

theorem h_metaReadable_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-! ## Layout facts -/

theorem writableImage_image_dev {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  simp only [InRange, InWritableImage, InImage, BitVec.toNat_ofNat] at *; omega

theorem vmlock_image_dev {a : BitVec 64} (h : InVmlock a) : InImage a := by
  simp only [InVmlock, InRange, InImage, vmlockAddr, BitVec.toNat_ofNat] at *; omega

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

theorem isRw_of_perm_vmMeta_dev {m m' : Memory} {a : BitVec 64} (hm : IsRw m a)
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) : IsRw m' a :=
  ⟨hp.trans hm.1, h_metaReadable_of hp hv hm.2⟩

theorem envOk_of_dev {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hm : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ⟨htp.trans h.1, fun a ha => isRw_of_perm_vmMeta_dev (h.2.1 a ha)
    (hm a (writableImage_image_dev ha)).1 (hm a (writableImage_image_dev ha)).2,
    fun a ha => (hvm a ha).trans (h.2.2 a ha)⟩

theorem envOk_wrote_offImage_dev {A : BitVec 64 → Prop} {s s' : State}
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x)
    (htp : s'.tpidrEl0 = s.tpidrEl0) (h : EnvOk s) : EnvOk s' :=
  envOk_of_dev h htp (fun a _ => ⟨w.perm a, w.vm a⟩)
    (fun a ha => w.rd a (fun h' => hA a h' (vmlock_image_dev ha)))

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {A : BitVec 64 → Prop} {s s' : State}
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x)
    (htp : s'.tpidrEl0 = s.tpidrEl0) (h : EnvOk s) : EnvOk s' := by
  apply ChachaPolyCt.Inst.envOk_wrote_offImage_dev <;> assumption

end
