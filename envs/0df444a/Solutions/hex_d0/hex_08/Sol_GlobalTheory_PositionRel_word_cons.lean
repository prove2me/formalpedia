-- Prove2me | solution 1 for GlobalTheory.PositionRel.word_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:39:40.981793+00:00
-- url     : https://prove2.me/submissions/04a49621-6296-45fd-b507-ccc1f8da72ee

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_PositionRel_word_succ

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
theorem _root_.solution {j : ℕ} (x : NC R S) (h : Fin j → NC R S) :
    word act (Fin.cons x h : Fin (j + 1) → NC R S) = act (eNC x) * word act h := by
  rw [word_succ, Fin.cons_zero, Fin.tail_cons]
end GlobalTheory.PositionRel
