-- Prove2me | solution 1 for GlobalTheory.BlockReps.gen_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:09:41.510543+00:00
-- url     : https://prove2.me/submissions/0b0a4a31-03c7-47ed-8fad-e887402b6754

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_d5.hex_5f.Thm_GlobalTheory_BlockReps_hw_unique
import Theorems.hex_c6.hex_e5.Thm_GlobalTheory_BlockReps_exists_hw
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
theorem _root_.solution (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    (hd : ∀ v ∈ W, v ∈ ⨆ μ, wtSub act μ) {μ : Ix p q → ℚ} {v : V} (hvW : v ∈ W) (hv : IsHW act μ v)
    (U : Submodule ℂ V) (hU : KStable act U) (hle : U ≤ gen act v) : U = ⊥ ∨ v ∈ U := by
  rw [or_iff_not_imp_left]
  intro h0
  have hUW : U ≤ W := hle.trans (gen_le hvW hW)
  haveI : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUW
  obtain ⟨ν, w, hwU, hw⟩ := exists_hw hL hU (fun x hx => hd x (hUW hx)) h0
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hw_unique hL hW hvW hv (hle hwU) hw).2
  exact (U.smul_mem_iff (left_ne_zero_of_smul hw.1)).1 hwU
end GlobalTheory.BlockReps
