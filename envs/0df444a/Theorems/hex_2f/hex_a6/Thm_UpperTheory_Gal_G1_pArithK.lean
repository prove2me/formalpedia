-- Prove2me | Theorems.hex_2f.hex_a6.Thm_UpperTheory_Gal_G1_pArithK
-- name    : UpperTheory.Gal.G1.pArithK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:52.217834+00:00
-- url     : https://prove2.me/theorems/2fa63c38-cac4-549a-9ff2-e78d8dbec5da
-- title:
--   G1: p Arith K
-- statement:
--   The G1 construction uses the p Arith K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PArithK.lean#L53-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PArithK.lean#L53-L104

import Mathlib
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
import Definitions.hex_8a.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateSqrtNeg
import Definitions.hex_69.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PArithK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC UpperTheory.Gal.W2.Seed UpperTheory.Gal.G1 UpperTheory.Gal.Int.Geo GlobalTheory.CongL
open scoped TensorProduct

theorem UpperTheory.Gal.G1.pArithK :
    BarEx → QuadEx → CEx → UnitMod → CodiffGen → CodiffUnit → IdemEx → RealGen → PosGen → DeltaEx → PerfOf → ArithK := by sorry
