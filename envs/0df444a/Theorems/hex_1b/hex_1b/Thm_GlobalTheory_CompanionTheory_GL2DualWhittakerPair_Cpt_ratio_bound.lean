-- Prove2me | Theorems.hex_1b.hex_1b.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_ratio_bound
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.ratio_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:49.69587+00:00
-- url     : https://prove2.me/theorems/1b1b2597-6b41-5f2a-85de-7d974ce456aa
-- title:
--   Cpt: ratio bound
-- statement:
--   The Cpt construction uses the ratio bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L134-L150

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.ratio_bound {ψ : AddChar F Circle} {ν : Fˣ →* ℂˣ} [MeasurableSpace F] [BorelSpace F]
    {V' : Submodule ℂ (GL (Fin 2) F → ℂ)} (H : WhittakerModelGL2 ψ ν ν⁻¹ V') {W₀ : GL (Fin 2) F → ℂ} (hW : W₀ ∈ V')
    {B C₀ : ℝ} (hB : ∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2,
      ‖W₀ (dg2 a 1 * k)‖ ≤ C₀ * (modulus (a : F) : ℝ) ^ ((1 : ℝ) / 2 - 1) ∧
        (W₀ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B))
    (x : F) (a b : Fˣ) (κ : GL (Fin 2) F) (hκ : κ ∈ GLnLocal.integralGL F 2)
    (hz : W₀ (uni2 x * dg2 a b * κ) ≠ 0) : (modulus ((a * b⁻¹ : Fˣ) : F) : ℝ) ≤ B := by sorry
