-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.clm_apply_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:04.013585+00:00
-- url     : https://prove2.me/submissions/c476e9a3-dc8a-463c-a671-fedd4baaf319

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
variable {n g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution {N : ℕ} (K : Ext N →L[ℂ] Ext N) (u : Ext N) (T' : Finset (Fin N)) :
    K u T' = ∑ T, u T * K (Pi.single T 1) T' := by
  have hu : u = ∑ T, u T • (Pi.single T (1 : ℂ) : Ext N) := by
    ext T0; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum, Finset.sum_apply]
  simp [map_smul]
end GlobalTheory.TorsionForm.StrNConj
