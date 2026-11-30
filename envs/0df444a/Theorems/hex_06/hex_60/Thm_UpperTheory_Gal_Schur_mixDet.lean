-- Prove2me | Theorems.hex_06.hex_60.Thm_UpperTheory_Gal_Schur_mixDet
-- name    : UpperTheory.Gal.Schur.mixDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:47.645794+00:00
-- url     : https://prove2.me/theorems/0660d1cc-849d-5e14-b143-a093b4aebbb3
-- title:
--   Schur: mix Det
-- statement:
--   The Schur construction uses the mix Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PMixDet.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PMixDet.lean#L13-L34

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_da.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PMixDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.mixDet :
    MixDet := by sorry
