-- Prove2me | solution 1 for Arm64Ct.rwN_wrote
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:43:23.485619+00:00
-- url     : https://prove2.me/submissions/54d289eb-2883-472b-a053-6a31b5f5c74d

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2

theorem isRw_of_wrote {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem rwN_wrote {A : BitVec 64 → Prop} {m m' : Memory} {x : BitVec 64} {n : Nat}
    (hw : Wrote A m m') (h : RwN m x n) : RwN m' x n := fun i hi => isRw_of_wrote hw (h i hi)

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem rwN_wrote_dev : type_of% @Arm64Ct.PartD.rwN_wrote := @Arm64Ct.PartD.rwN_wrote

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {A : BitVec 64 → Prop} {m m' : Memory} {x : BitVec 64} {n : Nat}
    (hw : Wrote A m m') (h : RwN m x n) : RwN m' x n := by
  apply Arm64Ct.DevD.rwN_wrote_dev <;> assumption

end
