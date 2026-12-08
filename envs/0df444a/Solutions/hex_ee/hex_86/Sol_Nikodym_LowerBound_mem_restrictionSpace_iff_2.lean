-- Prove2me | solution 2 for Nikodym.LowerBound.mem_restrictionSpace_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:56:41.726432+00:00
-- url     : https://prove2.me/submissions/6b70332f-b235-43b7-a238-03ab05ca82f0

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
theorem solution {v : MvPolynomial (Fin d) K ⧸ I} :
    v ∈ restrictionSpace I t ↔
      ∃ f ∈ restrictTotalDegree (Fin d) K t, Ideal.Quotient.mk I f = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
