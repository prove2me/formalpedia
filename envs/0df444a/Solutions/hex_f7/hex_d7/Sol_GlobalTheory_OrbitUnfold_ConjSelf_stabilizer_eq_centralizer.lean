-- Prove2me | solution 1 for GlobalTheory.OrbitUnfold.ConjSelf.stabilizer_eq_centralizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:22.436794+00:00
-- url     : https://prove2.me/submissions/2914fde2-96c0-4aa8-a231-6a2642a69474

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Theorems.hex_8c.hex_07.Thm_GlobalTheory_OrbitUnfold_ConjSelf_val_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open GlobalTheory.OrbitUnfold.ConjSelf
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.OrbitUnfold.ConjSelf
theorem _root_.solution (γ : ConjSelf Γ) :
    MulAction.stabilizer Γ γ = Subgroup.centralizer {val γ} := by
  ext η
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' := congrArg val h
    rw [val_smul] at h'
    calc η * val γ = η * val γ * η⁻¹ * η := by group
      _ = val γ * η := by rw [h']
  · intro h
    show of (η * val γ * η⁻¹) = γ
    rw [h]
    show val γ * η * η⁻¹ = val γ
    group
end GlobalTheory.OrbitUnfold.ConjSelf
