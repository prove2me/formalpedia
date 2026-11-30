-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.wedge_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:57:39.52313+00:00
-- url     : https://prove2.me/submissions/2d957ba2-5a8b-4ba4-9598-c25fed654fe7

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution {m : ℕ} {k : Fin m} {w : Ext m} {T : Finset (Fin m)} (h : wedge k w T ≠ 0) :
    k ∈ T ∧ w (T.erase k) ≠ 0 := by
  unfold wedge at h
  split_ifs at h with hk
  · exact ⟨hk, fun h0 => h (by rw [h0, mul_zero])⟩
  · exact absurd rfl h
end GlobalTheory.TorsionForm.StrNConj
