-- Prove2me | Theorems.hex_36.hex_3d.Thm_GlobalTheory_HCF_ReproSpan_integrable_chart_mul
-- name    : GlobalTheory.HCF.ReproSpan.integrable_chart_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:42.630966+00:00
-- url     : https://prove2.me/theorems/363de4dc-446c-5175-a9d2-b971e239fab3
-- title:
--   Repro Span: integrable chart mul
-- statement:
--   The Repro Span construction uses the integrable chart mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReproducingIdentityExtendsHarishChandraSpan.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReproducingIdentityExtendsHarishChandraSpan.lean#L23-L41

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_dd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.ReproSpan
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCF.ReproSpan.integrable_chart_mul (ψ : Sm E a) (g : GA E a) (β : Lie E a → ℂ) (hβ : Continuous β)
    (hc : HasCompactSupport β) (hs : tsupport β ⊆ invSet E a) :
    MeasureTheory.Integrable (fun x => chart ψ.1 g x * β x) := by sorry
