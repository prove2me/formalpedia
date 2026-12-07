-- Prove2me | Theorems.hex_1a.hex_df.Thm_GlobalTheory_CompanionTheory_GL2LocalData_WRepNProof_rW_mul_n
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof.rW_mul_n
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:18.058373+00:00
-- url     : https://prove2.me/theorems/1adfa5e6-e626-5af6-b383-363c77fac478
-- title:
--   WRep NProof: r W mul n
-- statement:
--   The WRep NProof construction uses the r W mul n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean#L22-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean#L22-L51

import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [Field E] [TopologicalSpace E] [MeasurableSpace E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof.rW_mul_n (hfin : Module.finrank F E = 2) (χ : AddChar F Circle) (σ : E ≃ₐ[F] E) (μ : Measure E) (lam : ℂ)
    (g : Matrix (Fin 2) (Fin 2) F) (b : F) (Φ : E → ℂ) :
    rWm χ σ μ lam (g * !![1, b; 0, 1]) Φ = rWm χ σ μ lam g (rWm χ σ μ lam !![1, b; 0, 1] Φ) := by sorry
