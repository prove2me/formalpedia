-- Prove2me | solution 1 for GlobalTheory.PositionRel.filt_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:58:05.619794+00:00
-- url     : https://prove2.me/submissions/05dc04e5-aa20-4998-983b-ecb57170e6ac

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_d0.hex_08.Thm_GlobalTheory_PositionRel_word_cons
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_PositionRel_word_mem
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_PositionRel_filt_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
namespace GlobalTheory.PositionRel
theorem _root_.solution {m : ℕ} (x : NC R S) : ∀ v ∈ filt act N m, act (eNC x) v ∈ filt act N (m + 1) :=
  filt_map act N (act (eNC x)) fun j hj h n => by
    rw [← Module.End.mul_apply, ← word_cons]
    exact word_mem act N (by omega) _ n
end GlobalTheory.PositionRel
