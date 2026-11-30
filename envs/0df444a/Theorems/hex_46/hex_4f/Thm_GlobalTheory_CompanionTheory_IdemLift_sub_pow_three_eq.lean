-- Prove2me | Theorems.hex_46.hex_4f.Thm_GlobalTheory_CompanionTheory_IdemLift_sub_pow_three_eq
-- name    : GlobalTheory.CompanionTheory.IdemLift.sub_pow_three_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:43.437421+00:00
-- url     : https://prove2.me/theorems/464f3877-dbcb-56db-88c2-a60a23a682f1
-- title:
--   Idem Lift: sub pow three eq
-- statement:
--   The Idem Lift construction uses the sub pow three eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftIdempotentAdicComplete.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftIdempotentAdicComplete.lean#L8-L12

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftIdempotentAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemLift

theorem GlobalTheory.CompanionTheory.IdemLift.sub_pow_three_eq {R : Type*} [CommRing R] {a b : R}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) : (a - b) ^ 3 = a - b := by sorry
