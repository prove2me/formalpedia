-- Prove2me | Theorems.hex_3e.hex_ae.Thm_GroundTheory_LocalField_psEval_mem
-- name    : GroundTheory.LocalField.psEval_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:25:19.233603+00:00
-- url     : https://prove2.me/theorems/3eaef97f-c97b-55dc-9811-6fcc185a9087
-- title:
--   Local Field: ps Eval mem
-- statement:
--   The Local Field construction uses the ps Eval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L251-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTatePoints.lean#L251-L257

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MvPowerSeries Topology Filter
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
variable [Algebra K Ω] [ValuativeExtension K Ω]
variable [Algebra.IsAlgebraic K Ω]

theorem GroundTheory.LocalField.psEval_mem {σ : Type*} [Finite σ] (f : MvPowerSeries σ 𝒪[K]) (E : IntermediateField K Ω)
    [FiniteDimensional K E] {x : σ → Ω} (hxE : ∀ i, x i ∈ E) (hx : ∀ i, valuation Ω (x i) < 1) :
    psEval f x ∈ E := by sorry
