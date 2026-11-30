-- Prove2me | Theorems.hex_11.hex_d4.Thm_UpperTheory_Gal_crystallineComparison_sameNormRing_of
-- name    : UpperTheory.Gal.crystallineComparison.sameNormRing_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:52.335189+00:00
-- url     : https://prove2.me/theorems/11d44c8d-c339-5afc-bb10-77904a9542f2
-- title:
--   crystalline Comparison: same Norm Ring of
-- statement:
--   The crystalline Comparison construction uses the same Norm Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PSameNormRing.lean#L25-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PSameNormRing.lean#L25-L47

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_2f.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSameNormRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.sameNormRing_of :
    NormRead → ValLift → PtsProd → CongrRad → SameNormRing := by sorry
