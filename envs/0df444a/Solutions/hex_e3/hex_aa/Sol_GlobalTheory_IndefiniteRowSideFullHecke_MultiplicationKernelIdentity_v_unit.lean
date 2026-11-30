-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.v_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:31.585395+00:00
-- url     : https://prove2.me/submissions/e00126b0-b18a-450d-a1cd-49bba3fc2cd7

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) {u : Int0 v} (hu : IsUnit u) : v (u : C) = 0 := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h1 : v (u : C) + v (w : C) = 0 := by
    rw [← v.map_mul, ← Subring.coe_mul, hw]; simp
  have hu0 : 0 ≤ v (u : C) := u.2
  have hw0 : 0 ≤ v (w : C) := w.2
  refine le_antisymm ?_ hu0
  calc v (u : C) ≤ v (u : C) + v (w : C) := le_add_of_nonneg_right hw0
    _ = 0 := h1
end GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
