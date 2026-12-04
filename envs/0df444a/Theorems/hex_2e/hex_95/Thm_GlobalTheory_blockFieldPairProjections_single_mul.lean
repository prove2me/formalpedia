-- Prove2me | Theorems.hex_2e.hex_95.Thm_GlobalTheory_blockFieldPairProjections_single_mul
-- name    : GlobalTheory.blockFieldPairProjections.single_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:24.981489+00:00
-- url     : https://prove2.me/theorems/2e95e03f-195c-50bf-9ce8-8906b3241880
-- title:
--   block Field Pair Projections: single mul
-- statement:
--   The block Field Pair Projections construction uses the single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L198-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L198-L205

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.blockFieldPairProjections.single_mul (v : HeightOneSpectrum (𝓞 L⁺)) (N : ℕ) (a : v.adicCompletion L⁺) :
    single v (N * a) = N • single v a := by sorry
