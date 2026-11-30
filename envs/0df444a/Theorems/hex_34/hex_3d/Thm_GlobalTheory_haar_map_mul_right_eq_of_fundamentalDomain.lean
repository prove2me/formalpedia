-- Prove2me | Theorems.hex_34.hex_3d.Thm_GlobalTheory_haar_map_mul_right_eq_of_fundamentalDomain
-- name    : GlobalTheory.haar_map_mul_right_eq_of_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:54:18.944291+00:00
-- url     : https://prove2.me/theorems/343d93f3-93d6-4d8a-906a-df5dcc5dbd12
-- title:
--   Global Theory: haar map mul right eq of fundamental Domain
-- statement:
--   The Global Theory construction uses the haar map mul right eq of fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HaarMapMulRightEqOfFiniteFundamentalDomain.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HaarMapMulRightEqOfFiniteFundamentalDomain.lean#L8-L38

import Mathlib
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NullMeasurableSetShearImage
import Definitions.hex_6c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightEqOfFiniteFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function
open scoped Pointwise
open GlobalTheory

theorem GlobalTheory.haar_map_mul_right_eq_of_fundamentalDomain (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (Γ N : Subgroup H) (hΓ : Countable Γ) (hNc : IsClosed (N : Set H)) (κ : Measure N) (𝓝 : Set N)
    (hκ : κ.IsHaarMeasure) (h𝓝 : IsFundamentalDomain (Γ.subgroupOf N) 𝓝 κ) (hfin : κ 𝓝 ≠ ⊤) (n₀ : N) :
    κ.map (· * n₀) = κ := by sorry
