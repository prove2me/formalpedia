-- Prove2me | Theorems.hex_33.hex_b9.Thm_UpperTheory_Gal_Schur_schurYOff_of
-- name    : UpperTheory.Gal.Schur.schurYOff_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:54.88524+00:00
-- url     : https://prove2.me/theorems/33b9bd99-3c50-5eaa-a5e0-00e8e06efd7e
-- title:
--   Schur: schur YOff of
-- statement:
--   The Schur construction uses the schur YOff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYOffOf.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYOffOf.lean#L11-L31

import Mathlib
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffClr
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_35.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOffOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.schurYOff_of : OffClrRed → VdmSplit → SchurYOff := by sorry
