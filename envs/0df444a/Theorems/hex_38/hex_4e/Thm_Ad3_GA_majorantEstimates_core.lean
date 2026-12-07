-- Prove2me | Theorems.hex_38.hex_4e.Thm_Ad3_GA_majorantEstimates_core
-- name    : Ad3.GA.majorantEstimates.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:31.001291+00:00
-- url     : https://prove2.me/theorems/384ee423-1cff-5e94-be1b-aee439013092
-- title:
--   majorant Estimates: core
-- statement:
--   The majorant Estimates construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L150-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L150-L248

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_c0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThreeStatement
import Definitions.hex_39.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLowerStatement
import Definitions.hex_f6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBoundStatement
import Definitions.hex_e6.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatDoubleCosetEqOfRowDetStatement
import Definitions.hex_2b.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionStatement
import Definitions.hex_25.hex_26.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[ℚ]
open Ad3.GA.majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem Ad3.GA.majorantEstimates.core {Ω : Set 𝔸f} (hΩ : IsCompact Ω) {C : Set G3} (hC : IsCompact C)
    {Φ0 Φ1 Ψ : G3 → 𝔸[ℚ]} (h0 : Continuous Φ0) (h1 : Continuous Φ1) (hΨ : Continuous Ψ)
    (T : ℕ) (Cg K0 : ℝ) (hK0 : 0 ≤ K0) :
    ∃ M : ℕ, 0 < M ∧ ∃ K : ℝ, ∀ (X : ℝ) (u v : (𝔸[ℚ])ˣ), ∀ m ∈ C, ∀ (x0 x1 y : ℚ) (z : Fin 3 → ℚ),
      algebraMap ℚ 𝔸[ℚ] x0 = v * Φ0 m → algebraMap ℚ 𝔸[ℚ] x1 = v * Φ1 m →
      algebraMap ℚ 𝔸[ℚ] y = u * v ^ 2 * Ψ m → (∀ i, z i = 0 ∨ z i = x0 ∨ z i = x1) →
      ((IdeleGroup.ideleModule ℚ u : ℝ) * IdeleGroup.ideleModule ℚ v)⁻¹ ≤
        K0 * Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[ℚ]) →
      X ≤ Cg / ((IdeleGroup.ideleModule ℚ u : ℝ) * IdeleGroup.ideleModule ℚ v) ^ T /
        ((1 + ‖(u : 𝔸[ℚ]).1 Rat.infinitePlace‖) * (1 + ‖(v : 𝔸[ℚ]).1 Rat.infinitePlace‖)) ^ (3 * (T + 3)) →
      (X ≠ 0 → (u : 𝔸[ℚ]).2 ∈ Ω ∧ (v : 𝔸[ℚ]).2 ∈ Ω) →
      X ≤ K * F M (x0, x1, y) := by sorry
