-- Prove2me | Theorems.hex_2a.hex_1d.Thm_UpperTheory_Gal_G1_RootAt_holds
-- name    : UpperTheory.Gal.G1.RootAt_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:22:46.853709+00:00
-- url     : https://prove2.me/theorems/2a1dee5d-6dc1-5c11-8904-fbadfc39ca86
-- title:
--   G1: Root At holds
-- statement:
--   The G1 construction uses the Root At holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/ExistsAuxiliaryPrime.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/ExistsAuxiliaryPrime.lean#L17-L17

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_SetupBasicHolds
import Definitions.hex_96.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNormHolds
import Definitions.hex_0a.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PAuxPrime
import Definitions.hex_69.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PArithK
import Definitions.hex_53.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PScOf
import Definitions.hex_7c.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PRootAt
import Definitions.hex_43.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PStdForm
import Definitions.hex_d1.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_ExistsAuxiliaryPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.W2.Seed
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G1

theorem UpperTheory.Gal.G1.RootAt_holds : RootAt := by sorry
