-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.sameBlock_trans
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:51:23.412668+00:00
-- url     : https://prove2.me/submissions/e31fa624-85cf-4913-8922-33876e9b08a8

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}
theorem solution {a b c : Ix R S} (h₁ : sameBlock a b) (h₂ : sameBlock b c) : sameBlock a c := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp_all [sameBlock]
