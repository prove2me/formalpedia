-- Prove2me | solution 1 for GlobalTheory.HarmLine.zR_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:13:12.154403+00:00
-- url     : https://prove2.me/submissions/b4499800-d437-490a-8654-1b8a0fa36468

import Mathlib
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZRYRCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HarmLine
namespace GlobalTheory.HarmLine
theorem _root_.solution (m n p : ℕ) : Function.Injective (zR m n p) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [zR, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2
end GlobalTheory.HarmLine
