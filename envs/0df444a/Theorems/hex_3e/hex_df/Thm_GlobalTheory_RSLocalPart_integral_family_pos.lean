-- Prove2me | Theorems.hex_3e.hex_df.Thm_GlobalTheory_RSLocalPart_integral_family_pos
-- name    : GlobalTheory.RSLocalPart.integral_family_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:12:13.488138+00:00
-- url     : https://prove2.me/theorems/3edf6aaa-9c1f-5e8c-9d00-29b4c698c252
-- title:
--   RSLocal Part: integral family pos
-- statement:
--   The RSLocal Part construction uses the integral family pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuous.lean#L20-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuous.lean#L20-L79

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.RSLocalPart.integral_family_pos (μ : Measure G) [μ.IsHaarMeasure] (Γ : Subgroup G) [Countable Γ] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {O K : Set G} (hO : IsOpen O) (hK : IsCompact K)
    (hOΓ : ∀ γ ∈ Γ, ∀ g ∈ O, γ * g ∈ O) {B : ℝ → G → ℝ} (hc : Continuous (Function.uncurry B))
    (hB0 : ∀ x g, 0 ≤ B x g) (hBΓ : ∀ x, ∀ γ ∈ Γ, ∀ g, B x (γ * g) = B x g)
    (hs : ∀ x, ∀ g ∈ O, B x g ≠ 0 → ∃ γ ∈ Γ, γ * g ∈ K) (h1 : ∀ x, ∃ g ∈ O, B x g ≠ 0) :
    (∀ x : ℝ, IntegrableOn (B x) (𝓕 ∩ O) μ) ∧
      (Continuous fun x : ℝ => ∫ g in 𝓕 ∩ O, B x g ∂μ) ∧ ∀ x : ℝ, 0 < ∫ g in 𝓕 ∩ O, B x g ∂μ := by sorry
