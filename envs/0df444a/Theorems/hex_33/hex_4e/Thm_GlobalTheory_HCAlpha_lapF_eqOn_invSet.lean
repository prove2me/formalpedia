-- Prove2me | Theorems.hex_33.hex_4e.Thm_GlobalTheory_HCAlpha_lapF_eqOn_invSet
-- name    : GlobalTheory.HCAlpha.lapF_eqOn_invSet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:55:23.050556+00:00
-- url     : https://prove2.me/theorems/334e63a0-4713-560b-8bad-a0630dd66ff9
-- title:
--   HCAlpha: lap F eq On inv Set
-- statement:
--   The HCAlpha construction uses the lap F eq On inv Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartLeftInvariantLaplacianOpPowEqIterate.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartLeftInvariantLaplacianOpPowEqIterate.lean#L21-L25

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.HCAlpha
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCAlpha.lapF_eqOn_invSet {f f' : Lie E a → ℂ} (h : Set.EqOn f f' (invSet E a)) :
    Set.EqOn (lapF E a f) (lapF E a f') (invSet E a) := by sorry
