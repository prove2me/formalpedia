-- Prove2me | solution 1 for GlobalTheory.BlockReps.casK_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:33.046836+00:00
-- url     : https://prove2.me/submissions/41870abf-11f5-4937-8d79-ab55dacfc58f

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_85.hex_40.Thm_GlobalTheory_BlockReps_casK_comm
import Theorems.hex_53.hex_73.Thm_GlobalTheory_TensorHW_mem_wt
import Theorems.hex_00.hex_86.Thm_GlobalTheory_TensorHW_same_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (hL : IsKLieAct act) {μ : Ix p q → ℚ} {x : V} (hx : x ∈ wtSub act μ) :
    casK act x ∈ wtSub act μ := by
  rw [mem_wt] at hx ⊢
  intro a
  rw [← Module.End.mul_apply, (casK_comm hL (same_refl a)).eq, Module.End.mul_apply, hx, map_smul]
end GlobalTheory.BlockReps
