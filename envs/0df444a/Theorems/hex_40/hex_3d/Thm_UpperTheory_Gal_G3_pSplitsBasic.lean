-- Prove2me | Theorems.hex_40.hex_3d.Thm_UpperTheory_Gal_G3_pSplitsBasic
-- name    : UpperTheory.Gal.G3.pSplitsBasic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:49:14.527839+00:00
-- url     : https://prove2.me/theorems/403d90cf-a8f8-5737-8eb5-e8c5994376d2
-- title:
--   G3: p Splits Basic
-- statement:
--   The G3 construction uses the p Splits Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PSplitsBasic.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PSplitsBasic.lean#L54-L56

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.GalV
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3

theorem UpperTheory.Gal.G3.pSplitsBasic : SplitsPts → PtsOfSplits → SplitsBasic := by sorry
