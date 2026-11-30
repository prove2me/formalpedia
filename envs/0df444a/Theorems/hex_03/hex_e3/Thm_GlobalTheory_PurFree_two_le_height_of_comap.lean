-- Prove2me | Theorems.hex_03.hex_e3.Thm_GlobalTheory_PurFree_two_le_height_of_comap
-- name    : GlobalTheory.PurFree.two_le_height_of_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:30.999506+00:00
-- url     : https://prove2.me/theorems/03e3aa71-be6c-55fd-b8b9-e766b6a15337
-- title:
--   Pur Free: two le height of comap
-- statement:
--   The Pur Free construction uses the two le height of comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfIsIntegrallyClosed.lean#L100-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeOfIsIntegrallyClosed.lean#L100-L147

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree

theorem GlobalTheory.PurFree.two_le_height_of_comap (R A : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra.IsIntegral R A] [FaithfulSMul R A] (h2 : ringKrullDim R = 2)
    (P : Ideal A) (hPp : P.IsPrime) (hP : P.comap (algebraMap R A) = maximalIdeal R) :
    2 ≤ P.height := by sorry
