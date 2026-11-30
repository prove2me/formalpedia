-- Prove2me | Theorems.hex_17.hex_ac.Thm_Nikodym_LowerBound_affineHilbertPoly_eq_evPoly
-- name    : Nikodym.LowerBound.affineHilbertPoly_eq_evPoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:34.331552+00:00
-- url     : https://prove2.me/theorems/17ac401e-1a23-5c09-98a3-639c0975f907
-- title:
--   Lower Bound: affine Hilbert Poly eq ev Poly
-- statement:
--   Blueprint A03: `affineHilbertPoly I = evPoly (hilbert I)`, by definition.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L208-L210
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L208-L210

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.affineHilbertPoly_eq_evPoly (I : Ideal (MvPolynomial (Fin d) K)) :
    affineHilbertPoly I = evPoly (hilbert I) := by sorry
