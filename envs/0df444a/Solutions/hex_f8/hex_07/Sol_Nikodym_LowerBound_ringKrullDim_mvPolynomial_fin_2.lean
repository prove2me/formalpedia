-- Prove2me | solution 2 for Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:27.505177+00:00
-- url     : https://prove2.me/submissions/c3c7a7d7-8b57-4faf-8d97-593fa03e580b

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
theorem solution :
    ringKrullDim (MvPolynomial (Fin d) K) = (d : WithBot ℕ∞) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
