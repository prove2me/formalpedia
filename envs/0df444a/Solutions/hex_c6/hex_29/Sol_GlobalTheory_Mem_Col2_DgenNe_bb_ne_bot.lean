-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DgenNe.bb_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:49.978486+00:00
-- url     : https://prove2.me/submissions/18a86f14-67ab-4e4b-b38a-a2d2a7ff2db2

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntMemInverseHalfDifferent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DgenNe
namespace GlobalTheory.Mem.Col2.DgenNe
theorem _root_.solution {R : Ranks} (H : Host R) : H.𝔟 ≠ ⊥ := by
  intro h
  have h1 := H.𝔟_spec.1
  rw [h, Ideal.bot_mul] at h1
  exact differentIdeal_ne_bot h1
end GlobalTheory.Mem.Col2.DgenNe
