-- Prove2me | Theorems.hex_34.hex_d8.Thm_GlobalTheory_ae_measure_subgroup_slice_fundamentalDomain
-- name    : GlobalTheory.ae_measure_subgroup_slice_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:07.717457+00:00
-- url     : https://prove2.me/theorems/34d8185a-6e21-5272-953e-8bcb5deb959e
-- title:
--   Global Theory: ae measure subgroup slice fundamental Domain
-- statement:
--   The Global Theory construction uses the ae measure subgroup slice fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSubgroupMeasureConst.lean#L26-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSubgroupMeasureConst.lean#L26-L87

import Mathlib
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory

theorem GlobalTheory.ae_measure_subgroup_slice_fundamentalDomain {G : Type} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (H : Subgroup G) (ν : Measure H) [SFinite ν] (Γ : Subgroup G) [Countable Γ]
    (hΓH : Γ ≤ H) (hinv : ∀ γ ∈ Γ.subgroupOf H, MeasurePreserving (fun p : H => γ * p) ν ν)
    (𝓓 : Set G) (h𝓓 : IsFundamentalDomain Γ 𝓓 μ) (E : Set H)
    (hE : IsFundamentalDomain (Γ.subgroupOf H) E ν) :
    ∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓} = ν E := by sorry
