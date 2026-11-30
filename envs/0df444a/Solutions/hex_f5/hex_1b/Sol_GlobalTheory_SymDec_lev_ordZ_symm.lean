-- Prove2me | solution 1 for GlobalTheory.SymDec.lev_ordZ_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:06:12.803571+00:00
-- url     : https://prove2.me/submissions/43c7dd1f-8b0d-447c-94fc-f9c132ef05d7

import Mathlib
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_51.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecomposition
import Theorems.hex_57.hex_61.Thm_GlobalTheory_SymDec_ordZ_inl
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_SymDec_ordZ_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SymDec
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
variable {k : Type} [Field k] {κ c : ℕ} (t : Type) [Fintype t] [DecidableEq t]
namespace GlobalTheory.SymDec
theorem _root_.solution (hc : 0 + c = c) (p : ℕ) (z : XIx (Fin κ) t 0 ⊕ Fin c) :
    lev p ((ordZ t hc).symm z) = lev p z := by
  obtain ⟨w, rfl⟩ := (ordZ t hc).surjective z
  rw [Equiv.symm_apply_apply]
  rcases w with i | i
  · rw [ordZ_inl]; rfl
  · rw [ordZ_inr]; rfl
end GlobalTheory.SymDec
