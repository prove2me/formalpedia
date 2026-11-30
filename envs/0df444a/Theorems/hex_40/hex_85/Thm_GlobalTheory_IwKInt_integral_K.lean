-- Prove2me | Theorems.hex_40.hex_85.Thm_GlobalTheory_IwKInt_integral_K
-- name    : GlobalTheory.IwKInt.integral_K
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:59.256826+00:00
-- url     : https://prove2.me/theorems/4085cb36-773c-410a-8242-2988c64bde6c
-- title:
--   Iw KInt: integral K
-- statement:
--   The Iw KInt construction uses the integral K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L165-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L165-L188

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.IwKInt.integral_K (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Q K : Subgroup G}
    (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G)) (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k)
    [LocallyCompactSpace Q] (κ : Measure K) [κ.IsHaarMeasure] {F : G → ℂ} (hF : Continuous F)
    (law : ∀ (q : Q) x, F (q * x) = ((modularCharacterFun q : ℝ) : ℂ) * F x) (g : G) :
    ∫ k, F (k.1 * g) ∂κ = ∫ k, F k.1 ∂κ := by sorry
