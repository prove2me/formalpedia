-- Prove2me | solution 1 for P2M_GlobalTheory_KZ_ES_JStab_eOm_ne_zero__cf3d5cda7764
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:15:31.755545+00:00
-- url     : https://prove2.me/submissions/a6aa59cc-72e0-46ff-8627-5353412afae7

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_45.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSlTwoIntSmulOfFixesJK
import Theorems.hex_d2.hex_a0.Thm_GlobalTheory_KZ_ES_JStab_eps_eOm_of_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.JStab
namespace GlobalTheory.KZ.ES.JStab
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (x : ℚ) :
    eOm ε x ≠ 0 := by
  intro h0
  have := eps_eOm_of_alg ε x
  rw [h0, map_zero] at this
  exact Complex.exp_ne_zero _ this.symm
end GlobalTheory.KZ.ES.JStab
