-- Prove2me | solution 1 for Arm64Ct.memFrame_of_wrote
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:46:55.847725+00:00
-- url     : https://prove2.me/submissions/4c263cbc-b368-4c44-aada-b265acd1c9fa

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem memFrame_of_wrote {A : BitVec 64 → Prop} {s₀ s : State} (h : Wrote A s₀.mem s.mem) :
    MemFrame A s₀ s :=
  fun a ha => ⟨h.perm a, h.vm a, h.rd a ha⟩

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem memFrame_of_wrote_dev : type_of% @Arm64Ct.PartD.memFrame_of_wrote := @Arm64Ct.PartD.memFrame_of_wrote

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {A : BitVec 64 → Prop} {s₀ s : State} (h : Wrote A s₀.mem s.mem) :
    MemFrame A s₀ s := by
  apply Arm64Ct.DevD.memFrame_of_wrote_dev <;> assumption

end
