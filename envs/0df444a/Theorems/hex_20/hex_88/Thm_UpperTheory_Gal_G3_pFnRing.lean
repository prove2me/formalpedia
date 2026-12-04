-- Prove2me | Theorems.hex_20.hex_88.Thm_UpperTheory_Gal_G3_pFnRing
-- name    : UpperTheory.Gal.G3.pFnRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:43:05.035925+00:00
-- url     : https://prove2.me/theorems/208879aa-d5dd-5a7a-b6d5-a6469c0c11da
-- title:
--   G3: p Fn Ring
-- statement:
--   The G3 construction uses the p Fn Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PFnRing.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PFnRing.lean#L158-L164

import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_0c.hex_64.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PFnRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.G3
open UpperTheory.Gal.G3.FunctionRings

theorem UpperTheory.Gal.G3.pFnRing : FnRing := by sorry
