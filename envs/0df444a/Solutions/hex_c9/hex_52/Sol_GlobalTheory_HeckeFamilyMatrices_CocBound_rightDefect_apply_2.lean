-- Prove2me | solution 2 for GlobalTheory.HeckeFamilyMatrices.CocBound.rightDefect_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:40:04.813312+00:00
-- url     : https://prove2.me/submissions/92bd9929-0106-4574-b295-ec8da534a4b7

import Mathlib
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_7d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound
variable {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E]
theorem solution (ρ : G → E →ₗ[ℂ] E) (t : G) (u : G → E) (x : G) :
    rightDefect ρ t u x = u (x * t) - ρ t (u x) := by 
  rfl
