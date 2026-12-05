-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.comm_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:51:23.490006+00:00
-- url     : https://prove2.me/submissions/75986206-67b6-4c3b-8713-f0b0d0a5daa8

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
theorem solution (Z : Mat R S) (a b c d : Ix R S) :
    ((Z * Matrix.single a b (1 : ℂ) - Matrix.single a b 1 * Z : Mat R S)) c d =
      Z c a * (if d = b then 1 else 0) - (if c = a then 1 else 0) * Z b d := by
  by_cases hd : d = b <;> by_cases hc : c = a
  all_goals (try subst hd); (try subst hc); simp [Matrix.sub_apply, *]
