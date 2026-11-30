-- Prove2me | Theorems.hex_09.hex_52.Thm_GlobalTheory_PosDom_levi_base_change
-- name    : GlobalTheory.PosDom.levi_base_change
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:55.413943+00:00
-- url     : https://prove2.me/theorems/095216ce-0db2-4bf6-b633-37cd97191298
-- title:
--   Pos Dom: levi base change
-- statement:
--   The Pos Dom construction uses the levi base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L16-L41

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PosDom.levi_base_change (A : FinHolAtlas e X) (Q : LocPot X) (hQ : IsPotential A Q) (x p : X)
    (j : Fin A.n) (z : Fin e → ℂ) (hz : z ∈ (A.chart j).target)
    (hx : (A.chart j).symm z ∈ Q.U x) (hp : (A.chart j).symm z ∈ Q.U p) (u : Fin e → ℂ) :
    levi (Q.φ x ∘ (A.chart j).symm) z u = levi (Q.φ p ∘ (A.chart j).symm) z u := by sorry
