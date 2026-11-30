-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.join_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:59:50.20569+00:00
-- url     : https://prove2.me/submissions/8217c67e-961c-4e6d-870d-b220faa9cf6b

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_79.hex_a5.Thm_GlobalTheory_TorsionForm_StrNConj_castAdd_mem_join
import Theorems.hex_62.hex_47.Thm_GlobalTheory_TorsionForm_StrNConj_natAdd_mem_join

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
variable {m g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution : Function.Injective (fun p : Finset (Fin m) × Finset (Fin g) => join p.1 p.2) := by
  rintro ⟨S, I⟩ ⟨S', I'⟩ h
  simp only at h
  have h1 : S = S' := by
    ext s; rw [← castAdd_mem_join S I, ← castAdd_mem_join S' I', h]
  have h2 : I = I' := by
    ext j; rw [← natAdd_mem_join S I, ← natAdd_mem_join S' I', h]
  rw [h1, h2]
end GlobalTheory.TorsionForm.StrNConj
