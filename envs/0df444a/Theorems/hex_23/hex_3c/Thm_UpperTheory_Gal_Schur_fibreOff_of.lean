-- Prove2me | Theorems.hex_23.hex_3c.Thm_UpperTheory_Gal_Schur_fibreOff_of
-- name    : UpperTheory.Gal.Schur.fibreOff_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:43.585513+00:00
-- url     : https://prove2.me/theorems/233c4de6-9c2a-5948-85d0-7614e291cc85
-- title:
--   Schur: fibre Off of
-- statement:
--   The Schur construction uses the fibre Off of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PFibreOff.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PFibreOff.lean#L14-L59

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_41.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PFibreOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.fibreOff_of :
    SchurYOff → SchurHomog → SchurDet → FibreOff := by sorry
