-- Prove2me | solution 1 for GlobalTheory.AmbCrd.rdx_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:55:43.16788+00:00
-- url     : https://prove2.me/submissions/78ad1dc3-cda3-470c-8069-c974dc9e10ed

import Mathlib
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Theorems.hex_b9.hex_a2.Thm_GlobalTheory_AmbCrd_rdx_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.AmbCrd
open Formalism.L2.DIV
variable {K : Type} [Field K]
namespace GlobalTheory.AmbCrd
theorem _root_.solution {a : ℕ} (h : a = a) (x : Fin a → K) : rdx h x = x := by
  funext i
  rw [rdx_apply]
  rfl
end GlobalTheory.AmbCrd
