-- Prove2me | Theorems.hex_25.hex_cd.Thm_GlobalTheory_IwKInt_integral_part
-- name    : GlobalTheory.IwKInt.integral_part
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:12:04.972526+00:00
-- url     : https://prove2.me/theorems/25cd6f1e-c1c0-58e3-91df-f89c721069c9
-- title:
--   Iw KInt: integral part
-- statement:
--   The Iw KInt construction uses the integral part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L190-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L190-L237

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

theorem GlobalTheory.IwKInt.integral_part (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Q K : Subgroup G}
    (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G)) (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k)
    [LocallyCompactSpace Q] (π : G →* G) (hπ : Continuous π) (hπQ : ∀ q ∈ Q, π q ∈ Q) (hπK : ∀ k ∈ K, π k ∈ K)
    (hcomm : ∀ x y, Commute ((π x)⁻¹ * x) (π y)) (K' : Subgroup G) (hK' : ∀ k, k ∈ K' ↔ k ∈ K ∧ π k = k)
    (hidem : ∀ x, π (π x) = π x) (κ : Measure K') [κ.IsHaarMeasure] {f : G → ℂ} (hf : Continuous fun x => f (π x))
    (law : ∀ (q : Q) x, f (π q * π x) = ((modularCharacterFun (⟨π q, hπQ q q.2⟩ : Q) : ℝ) : ℂ) * f (π x))
    {g : G} (hg : π g = g) : ∫ k, f (k.1 * g) ∂κ = ∫ k, f k.1 ∂κ := by sorry
