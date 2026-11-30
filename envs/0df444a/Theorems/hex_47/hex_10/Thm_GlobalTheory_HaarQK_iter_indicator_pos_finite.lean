-- Prove2me | Theorems.hex_47.hex_10.Thm_GlobalTheory_HaarQK_iter_indicator_pos_finite
-- name    : GlobalTheory.HaarQK.iter_indicator_pos_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:35:57.02299+00:00
-- url     : https://prove2.me/theorems/471017f4-e9ad-49b1-aa07-ebebe4d7b7a0
-- title:
--   Haar QK: iter indicator pos finite
-- statement:
--   The Haar QK construction uses the iter indicator pos finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureClosedCompactDecomp.lean#L133-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureClosedCompactDecomp.lean#L133-L152

import Mathlib
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Topology Pointwise
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.HaarQK
attribute [local instance] secondCountable_subgroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Q K : Subgroup G} [LocallyCompactSpace Q] [CompactSpace K]
  (ν : Measure Q) (κ : Measure K) [ν.IsHaarMeasure] [κ.IsHaarMeasure]

theorem GlobalTheory.HaarQK.iter_indicator_pos_finite (hQ : IsClosed (Q : Set G)) {S : Set G} (hS : IsCompact S)
    (m : Q × K → G) (hm : Continuous m) (h1 : m 1 ∈ interior S) {C : Set G} (hC : IsCompact C)
    (hmC : ∀ p, m p ∈ S → (p.1 : G) ∈ C) :
    ∫⁻ k, ∫⁻ q, S.indicator 1 (m (q, k)) ∂ν ∂κ ≠ 0 ∧
      ∫⁻ k, ∫⁻ q, S.indicator 1 (m (q, k)) ∂ν ∂κ ≠ ⊤ := by sorry
