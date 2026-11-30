-- Prove2me | Theorems.hex_00.hex_30.Thm_GlobalTheory_ZH_WeightBundle_sum_pow_neg_val
-- name    : GlobalTheory.ZH.WeightBundle.sum_pow_neg_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:30:03.79611+00:00
-- url     : https://prove2.me/theorems/0030559a-75ed-5abc-bc14-9de28d934222
-- title:
--   Weight Bundle: sum pow neg val
-- statement:
--   The Weight Bundle construction uses the sum pow neg val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NsmulEqZeroOfCast.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NsmulEqZeroOfCast.lean#L13-L27

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle

theorem GlobalTheory.ZH.WeightBundle.sum_pow_neg_val {o G : Type} [CommRing o] [IsDomain o] [AddCommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    {w : o} (hw : IsPrimitiveRoot w N) (f : G →+ ZMod N) :
    ∑ a, w ^ (-(f a)).val = if f = 0 then (Fintype.card G : o) else 0 := by sorry
