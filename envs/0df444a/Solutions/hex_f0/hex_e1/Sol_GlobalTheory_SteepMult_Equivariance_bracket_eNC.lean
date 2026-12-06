-- Prove2me | solution 1 for GlobalTheory.SteepMult.Equivariance.bracket_eNC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T19:30:11.683796+00:00
-- url     : https://prove2.me/submissions/4a31caa2-1f85-4293-8542-c09b4ee37f58

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant
import Theorems.hex_69.hex_b7.Thm_GlobalTheory_SteepMult_Filt_bracket_eNC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Equivariance
variable {R S : ℕ}
theorem _root_.solution {Z : Mat R S} (hZ : IsKC Z) (x : NC R S) :
    Z * eNC x - eNC x * Z = ∑ y, adP Z y x • eNC y := by
  first
  | exact (GlobalTheory.SteepMult.Filt.bracket_eNC hZ x)
  | (intros; exact (GlobalTheory.SteepMult.Filt.bracket_eNC hZ x))
  | (apply GlobalTheory.SteepMult.Filt.bracket_eNC <;> first | assumption | infer_instance)
